module
public import Research.Combinatorics.ProjectedCensusFV2Balanced
public import Research.Combinatorics.ProjectedCensusFV2Existence
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section
namespace ProjectedCensusFV2Semantic

open ProjectedCensusFV2Existence ProjectedCensusFV2Inverse ProjectedCensusFV2Gauss
open ProjectedCensusFV2Balanced Research.ProjectedCensus.BinaryLinear

def pack {F : Type} {b : Nat} (enc : F → Vec b) (x : Fin 4 → F) : Vec (b*4) :=
  fun i => let j := finProdFinEquiv.symm i; enc (x j.2) j.1

theorem pack_injective {F : Type} {b : Nat} (enc : F → Vec b)
    (inj : Function.Injective enc) : Function.Injective (pack enc) := by
  intro x y h
  funext j
  apply inj
  funext i
  simpa [pack] using congrFun h (finProdFinEquiv (i,j))

theorem packed_family (m : Nat) (hm : 1 < m) :
    ∃ R : Raw, Spread R m (width m) (scale m ^ 4) (scale m ^ 3) ∧
      ∀ n, (R n).length = count m := by
  classical
  let b := 4 + Nat.clog 2 m * 2
  obtain ⟨F,field,finite,char,card,enc,inj,add⟩ := binary_field b (by unfold b; omega)
  have q : Fintype.card F = count m := by
    rw [card]
    unfold b count scale
    rw [pow_add, pow_mul]
    rfl
  have le := (scale_bounds m hm).1
  obtain ⟨E,h,irr,degree⟩ := modulus F (scale m) (by omega)
  let ts := (Finset.univ : Finset F).toList
  have full : ∀ t, t ∈ ts := by simp [ts]
  exact ⟨_, balanced m hm q E h irr degree ts full (Finset.nodup_toList _)
    (pack enc) (pack_injective enc inj) (by
      intro x y
      funext i
      exact add _ _ _)⟩

theorem projection_family (m : Nat) (hm : 1 < m) :
    ∃ R : Raw, ∀ n ≤ m, ∀ hp : width m ≤ n,
      (R n).length = count m ∧
      (∀ r ∈ R n,
        let M := complete r (width m) hp
        let inv := matVec (inverseMatrix (gaussPlan M))
        Function.LeftInverse inv (matVec M) ∧ Function.RightInverse inv (matVec M) ∧
        Function.Surjective (project r (width m) hp) ∧
        ∀ x y, project r (width m) hp (plus x y) =
          plus (project r (width m) hp x) (project r (width m) hp y)) ∧
      ∀ S : Finset (Vec n), scale m ^ 4 ≤ S.card →
        ∃ r ∈ R n, scale m ^ 3 ≤ (S.image (project r (width m) hp)).card := by
  obtain ⟨R,spread,len⟩ := packed_family m hm
  refine ⟨R,fun n hn hp => ⟨len n,?_,?_⟩⟩
  · intro r _
    have h := invert _ (completion r (width m) hp).1
    refine ⟨h.2.1,h.2.2,onto_label _ _ _,?_⟩
    intro x y
    unfold project
    rw [mat_add]
    rfl
  · intro S large
    rcases hp.eq_or_lt with eq | lt
    · subst n
      have pos : 0 < scale m := by have := (scale_bounds m hm).1; omega
      have nonempty : R (width m) ≠ [] := by
        intro e
        have l := len (width m)
        rw [e,List.length_nil] at l
        have : 0 < count m := by unfold count; positivity
        omega
      obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil _ nonempty
      refine ⟨r,hr,?_⟩
      have inj : Function.Injective (project r (width m) le_rfl) := by
        intro x y h
        apply (completion r (width m) le_rfl).1
        exact funext fun i => congrFun h i
      rw [Finset.card_image_of_injective _ inj]
      exact (Nat.pow_le_pow_right pos (by decide : 3 ≤ 4)).trans large
    · obtain ⟨r,hr,h⟩ := spread n hn lt S large
      exact ⟨r,hr,h.trans (refine_card r _ hp S)⟩

open ProjectedCensusFV2Original ProjectedCensusFV2Masks

noncomputable def census (C : CircuitList) (s : List Bool) : Option (List Bool) :=
  if h : 1 < budget s then
    let m := budget s
    let R := (packed_family m h).choose
    reconstruct C s (width m) (scale m ^ 4) (scale m ^ 3)
      (projections R m _ _ _ (packed_family m h).choose_spec.1) (inverses R (width m))
  else none

theorem original (C : CircuitList) (cover : Covers C) (s : List Bool) :
    (∀ w, census C s = some w → ValidWitness s w ∧ w.length ≤ s.length) ∧
      (census C s = none ↔ ¬ SAT s) := by
  unfold census
  split
  next h =>
    obtain ⟨hp,hd,hle,_⟩ := parameter_bounds _ h
    exact raw_reconstruction C cover s _ _ _ _ (packed_family _ h).choose_spec.1 hp hd hle
  next h =>
    have nil : s = [] := by
      unfold budget at h
      exact List.length_eq_zero_iff.mp (by omega)
    subst s
    have no : ¬ SAT [] := by
      rintro ⟨n,cs,_,eq,_⟩
      simp [ProjectedCensusFV8D.encodeCNF,ProjectedCensusFV8C.encodeNat] at eq
    simp [no]

end ProjectedCensusFV2Semantic

#print axioms ProjectedCensusFV2Semantic.pack
#print axioms ProjectedCensusFV2Semantic.pack_injective
#print axioms ProjectedCensusFV2Semantic.packed_family
#print axioms ProjectedCensusFV2Semantic.projection_family
#print axioms ProjectedCensusFV2Semantic.census
#print axioms ProjectedCensusFV2Semantic.original
