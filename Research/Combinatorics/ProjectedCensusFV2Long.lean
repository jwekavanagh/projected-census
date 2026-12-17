module
public import Research.Combinatorics.ProjectedCensusFV2Interpolation
public import Research.Combinatorics.ProjectedCensusFV2RootSearch

@[expose] public section
namespace ProjectedCensusFV2Long
open Polynomial ProjectedCensusFV2RootSearch ProjectedCensusFV2RootTable
open ProjectedCensusFV2Interpolation ProjectedCensusFV2Hash

variable {F : Type} [Field F] {k b : ℕ}

def table (c : Fin (k+1) × Fin (b+1) → F) : Table F :=
  fun i j => if hi : i < k+1 then if hj : j < b+1 then c (⟨i,hi⟩,⟨j,hj⟩) else 0 else 0

theorem table_spec (c : Fin (k+1) × Fin (b+1) → F) :
    Models k b (table c) (outer c) := by
  have y : (outer c).natDegree ≤ k :=
    natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_monomial_le _).trans (by omega)
  have read (i : Fin (k+1)) : (outer c).coeff i.val = blocks c i := by
    simp [outer,coeff_monomial,Finsupp.single_apply,Fin.val_inj]
  have x (i : ℕ) : ((outer c).coeff i).natDegree ≤ b := by
    by_cases hi : i < k+1
    · rw [read ⟨i,hi⟩]
      exact natDegree_sum_le_of_forall_le _ _ fun j _ =>
        (natDegree_monomial_le _).trans (by omega)
    · rw [coeff_eq_zero_of_natDegree_lt (y.trans_lt (by omega)),natDegree_zero]
      omega
  refine ⟨y,x,?_⟩
  intro i j
  unfold table
  split
  next hi =>
    split
    next hj =>
      rw [read ⟨i,hi⟩]
      exact (read_poly (fun l => c (⟨i,hi⟩,l)) ⟨j,hj⟩).symm
    next hj => exact (coeff_eq_zero_of_natDegree_lt ((x i).trans_lt (by omega))).symm
  next hi => rw [coeff_eq_zero_of_natDegree_lt (y.trans_lt (by omega)),coeff_zero]

theorem word_degree (F : Type) [Field F] (w : List Bool) :
    (word F w).natDegree ≤ w.length := by
  induction w with
  | nil => simp [word]
  | cons u w ih =>
    rw [word,List.length_cons]
    apply natDegree_add_le_of_degree_le
    · apply natDegree_mul_le.trans
      rw [natDegree_X]
      omega
    · simp

variable [Fintype F] [DecidableEq F]

def recover (L d : ℕ) (ps : List (F × F)) : Result :=
  let c := interpolate (Fintype.card F / 2 + 1) (ps.map (powers L))
  extract (4*L) (Fintype.card F / 2) d (table c)

theorem recover_spec (L N d : ℕ) (ps : List (F × F))
    (budget : ps.length ≤ Fintype.card F * L)
    (small : 4*L*N < Fintype.card F / 2) (hd : d ≤ N) :
    (recover L d ps).2 ≤ d*(4*L) ∧ (recover L d ps).1.length ≤ max 1 (4*L) ∧
    (∀ w ∈ (recover L d ps).1, w.length = d) ∧
    ∀ w : List Bool, w.length = d → (∀ x : F, (x,(word F w).eval x) ∈ ps) →
      w ∈ (recover L d ps).1 := by
  obtain ⟨nz,identity⟩ := long_interpolation L N ps budget small
  obtain ⟨ok,cost⟩ := extract_spec d (table_spec _) (outer_ne _ nz)
  refine ⟨cost,extract_width d (table_spec _) (outer_ne _ nz),fun w hw => ((ok w).mp hw).1,?_⟩
  intro w hw listed
  apply (ok w).mpr
  refine ⟨hw,?_⟩
  simpa only [outer,eval_finsetSum,eval_monomial,substPoly] using
    identity (word F w) ((word_degree F w).trans (hw.le.trans hd)) listed

def pairs (q L : ℕ) (e : Fin q ≃ F) (reply : F → List F) :=
  (List.ofFn e).flatMap fun x => ((reply x).take L).map fun y => (x,y)

omit [Field F] [DecidableEq F] [Fintype F] in
theorem pairs_spec (q L : ℕ) (e : Fin q ≃ F) (reply : F → List F) :
    (pairs q L e reply).length ≤ q*L ∧
    ∀ x y, y ∈ (reply x).take L → (x,y) ∈ pairs q L e reply := by
  constructor
  · have size (xs : List F) :
        (xs.flatMap fun x => ((reply x).take L).map fun y => (x,y)).length ≤ xs.length*L := by
      induction xs with
      | nil => simp
      | cons x xs ih =>
        rw [List.flatMap_cons,List.length_append,List.length_map,List.length_take,
          List.length_cons,Nat.succ_mul,Nat.add_comm]
        exact Nat.add_le_add ih (min_le_left _ _)
    simpa only [pairs,List.length_ofFn] using size (List.ofFn e)
  · intro x y hy
    exact List.mem_flatMap.mpr ⟨x,List.mem_ofFn.mpr (e.surjective x),
      List.mem_map.mpr ⟨y,hy,rfl⟩⟩

theorem long_branch (q L N d : ℕ) (e : Fin q ≃ F) (reply : F → List F)
    (small : 4*L*N < q / 2) (hd : d ≤ N) :
    let r := recover L d (pairs q L e reply)
    r.2 ≤ d*(4*L) ∧ r.1.length ≤ max 1 (4*L) ∧
    (∀ w ∈ r.1, w.length = d) ∧
    ∀ w : List Bool, w.length = d → (∀ x : F, (word F w).eval x ∈ (reply x).take L) →
      w ∈ r.1 := by
  rw [← Fintype.card_fin q, Fintype.card_congr e] at small
  obtain ⟨budget,mem⟩ := pairs_spec q L e reply
  have bound : (pairs q L e reply).length ≤ Fintype.card F * L := by
    rwa [← Fintype.card_congr e,Fintype.card_fin]
  obtain ⟨steps,len,width,ok⟩ := recover_spec L N d _ bound small hd
  exact ⟨steps,len,width,fun w hw h => ok w hw (fun x => mem _ _ (h x))⟩

theorem long_room (N M q L : ℕ) (padding : (N+2)^20 ≤ M)
    (long : M ≤ q^2) (cap : L^4 ≤ q) : 4*L*N < q / 2 := by
  have low : 10*(N+2) ≤ (N+2)^5 := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (le_trans (by decide : 10 ≤ 2^4)
      (Nat.pow_le_pow_left (by omega) _))
  have big : (10*(N+2))^2 ≤ q := by
    have sq : ((10*(N+2))^2)^2 ≤ q^2 := by
      apply le_trans _ (padding.trans long)
      apply le_trans (Nat.pow_le_pow_left (Nat.pow_le_pow_left low 2) 2)
      rw [← pow_mul,← pow_mul]
    nlinarith
  have ll : L^2 ≤ q := by
    by_cases hz : L = 0
    · simp [hz]
    exact (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 4)).trans cap
  have bound : 2*(4*L*N)+2 ≤ q := by
    have am : 2*L*(8*N) ≤ L^2+(8*N)^2 := by
      have h := sq_nonneg ((L : ℤ) - 8*N)
      zify
      nlinarith
    nlinarith
  omega

end ProjectedCensusFV2Long

#print axioms ProjectedCensusFV2Long.table
#print axioms ProjectedCensusFV2Long.table_spec
#print axioms ProjectedCensusFV2Long.word_degree
#print axioms ProjectedCensusFV2Long.recover
#print axioms ProjectedCensusFV2Long.recover_spec
#print axioms ProjectedCensusFV2Long.pairs
#print axioms ProjectedCensusFV2Long.pairs_spec
#print axioms ProjectedCensusFV2Long.long_branch
#print axioms ProjectedCensusFV2Long.long_room
