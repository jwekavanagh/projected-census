module
public import Research.Combinatorics.ProjectedCensusFV2Kernel
public import Research.Combinatorics.ProjectedCensusFV2A
public import Research.Combinatorics.ProjectedCensusFV2Hash
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section
namespace ProjectedCensusFV2Interpolation

open Polynomial ProjectedCensusFV2Kernel ProjectedCensusFV2Hash ProjectedCensusFV2A

variable {F : Type} [Field F] {k b : Nat}

def row (b : Nat) (p : F × (Fin k → F)) (c : Fin k × Fin b → F) : F :=
  ∑ i : Fin k, (∑ j : Fin b, c (i,j) * p.1 ^ j.val) * p.2 i

theorem linear (b : Nat) (p : F × (Fin k → F)) : LinearRow (row b p) := by
  intro x y a
  simp only [row, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]

noncomputable def blocks (c : Fin k × Fin b → F) (i : Fin k) : F[X] :=
  poly (fun j => c (i,j))

theorem nonzero (c : Fin k × Fin b → F) (h : c ≠ 0) : blocks c ≠ 0 := by
  intro e
  apply h
  funext ⟨i,j⟩
  have hi : blocks c i = 0 := congrFun e i
  exact (read_poly (fun t => c (i,t)) j).symm.trans (by
    change (blocks c i).coeff j.val = 0
    rw [hi, coeff_zero])

noncomputable def substPoly (c : Fin k × Fin b → F) (w : Fin k → F[X]) : F[X] :=
  ∑ i, blocks c i * w i

theorem subst_eval (c : Fin k × Fin b → F) (w : Fin k → F[X]) (x : F) :
    (substPoly c w).eval x = row b (x,fun i => (w i).eval x) c := by
  simp only [substPoly, row, blocks, poly, eval_finsetSum, eval_mul, eval_monomial]

theorem subst_degree (c : Fin k × Fin b → F) (w : Fin k → F[X])
    (d : Nat) (hw : ∀ i, (w i).natDegree ≤ d) :
    (substPoly c w).natDegree ≤ b - 1 + d := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply natDegree_mul_le_of_le _ (hw i)
  exact natDegree_sum_le_of_forall_le _ _ fun j _ =>
    (natDegree_monomial_le _).trans (by omega)

variable [DecidableEq F]

def interpolate (b : Nat) (ps : List (F × (Fin k → F))) : Fin k × Fin b → F :=
  solution finProdFinEquiv.symm (ps.map (row b))

theorem interpolation (b : Nat) (ps : List (F × (Fin k → F))) (room : ps.length < k*b) :
    blocks (interpolate b ps) ≠ 0 ∧
    ∀ p ∈ ps, row b p (interpolate b ps) = 0 := by
  have h := solution_spec finProdFinEquiv.symm (ps.map (row b))
    (by
      intro r hr
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp hr
      exact linear b p) (by simpa using room)
  exact ⟨nonzero _ h.1, fun p hp => h.2 _ (List.mem_map_of_mem hp)⟩

theorem identity [Fintype F] (b : Nat) (ps : List (F × (Fin k → F)))
    (room : ps.length < k*b) (w : Fin k → F[X]) (d : Nat)
    (hw : ∀ i, (w i).natDegree ≤ d) (small : b-1+d < Fintype.card F)
    (listed : ∀ x : F, (x,fun i => (w i).eval x) ∈ ps) :
    substPoly (interpolate b ps) w = 0 := by
  apply polynomial_zero_of_many_roots _ Finset.univ
  · rw [Finset.card_univ]
    exact lt_of_le_of_lt (subst_degree _ _ d hw) small
  · intro x _
    rw [subst_eval]
    exact (interpolation b ps room).2 _ (listed x)

def powers (L : Nat) (p : F × F) : F × (Fin (4*L+1) → F) :=
  (p.1, fun j => p.2 ^ j.val)

theorem long_interpolation [Fintype F] (L N : Nat) (ps : List (F × F))
    (budget : ps.length ≤ Fintype.card F * L)
    (small : 4*L*N < Fintype.card F / 2) :
    let c := interpolate (Fintype.card F / 2 + 1) (ps.map (powers L))
    blocks c ≠ 0 ∧ ∀ f : F[X], f.natDegree ≤ N →
      (∀ x : F, (x,f.eval x) ∈ ps) →
      substPoly c (fun j => f ^ j.val) = 0 := by
  let q := Fintype.card F
  have room : (ps.map (powers L)).length < (4*L+1)*(q/2+1) := by
    rw [List.length_map]
    apply lt_of_le_of_lt budget
    change q*L < _
    nlinarith [Nat.mul_le_mul_right L (show q ≤ 2*(q/2+1) by omega)]
  refine ⟨(interpolation _ _ room).1, ?_⟩
  intro f hf listed
  apply identity _ _ room _ (4*L*N)
  · intro i
    exact natDegree_pow_le.trans (Nat.mul_le_mul (by omega) hf)
  · omega
  · intro x
    have h := List.mem_map_of_mem (f := powers L) (listed x)
    simpa only [powers, eval_pow] using h

noncomputable def outer (c : Fin k × Fin b → F) : Polynomial (Polynomial F) :=
  ∑ i : Fin k, monomial i.val (blocks c i)

omit [DecidableEq F] in
theorem outer_ne (c : Fin k × Fin b → F) (h : blocks c ≠ 0) : outer c ≠ 0 := by
  intro hz
  apply h
  funext i
  have hi : (outer c).coeff i.val = blocks c i := by
    simp [outer, coeff_monomial, Finsupp.single_apply, Fin.val_inj]
  rw [hz, coeff_zero] at hi
  exact hi.symm

theorem candidate_cap (c : Fin k × Fin b → F) (h : blocks c ≠ 0)
    (S : Finset F[X]) (ok : ∀ f ∈ S, substPoly c (fun i => f ^ i.val) = 0) :
    S.card ≤ k - 1 := by
  have sub : S ⊆ (outer c).roots.toFinset := by
    intro f hf
    rw [Multiset.mem_toFinset, mem_roots (outer_ne c h), IsRoot.def]
    simpa only [outer, eval_finsetSum, eval_monomial, substPoly] using ok f hf
  apply (Finset.card_le_card sub).trans
  apply (Multiset.toFinset_card_le _).trans
  apply (card_roots' _).trans
  exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_monomial_le _).trans (by omega)

theorem long_list_bound [Fintype F] (L N : Nat) (ps : List (F × F))
    (budget : ps.length ≤ Fintype.card F * L)
    (small : 4*L*N < Fintype.card F / 2)
    (S : Finset F[X]) (degree : ∀ f ∈ S, f.natDegree ≤ N)
    (listed : ∀ f ∈ S, ∀ x : F, (x,f.eval x) ∈ ps) :
    S.card ≤ 4*L := by
  obtain ⟨nz,roots⟩ := long_interpolation L N ps budget small
  exact candidate_cap _ nz S fun f hf => roots f (degree f hf) (listed f hf)

end ProjectedCensusFV2Interpolation

#print axioms ProjectedCensusFV2Interpolation.row
#print axioms ProjectedCensusFV2Interpolation.linear
#print axioms ProjectedCensusFV2Interpolation.blocks
#print axioms ProjectedCensusFV2Interpolation.nonzero
#print axioms ProjectedCensusFV2Interpolation.substPoly
#print axioms ProjectedCensusFV2Interpolation.subst_eval
#print axioms ProjectedCensusFV2Interpolation.subst_degree
#print axioms ProjectedCensusFV2Interpolation.interpolate
#print axioms ProjectedCensusFV2Interpolation.interpolation
#print axioms ProjectedCensusFV2Interpolation.identity
#print axioms ProjectedCensusFV2Interpolation.powers
#print axioms ProjectedCensusFV2Interpolation.long_interpolation
#print axioms ProjectedCensusFV2Interpolation.outer
#print axioms ProjectedCensusFV2Interpolation.outer_ne
#print axioms ProjectedCensusFV2Interpolation.candidate_cap
#print axioms ProjectedCensusFV2Interpolation.long_list_bound
