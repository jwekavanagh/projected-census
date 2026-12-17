module
public import Research.Combinatorics.ProjectedCensusFV2Construct
public import Research.Combinatorics.ProjectedCensusFV2Explicit
public import Research.Combinatorics.ProjectedCensusFV2Semantic

@[expose] public section
namespace ProjectedCensusFV2Uniform

open Research.ProjectedCensus.BinaryLinear ProjectedCensusFV2Gauss
open ProjectedCensusFV2Exact ProjectedCensusFV2Explicit ProjectedCensusFV2Semantic
open ProjectedCensusFV2Construct ProjectedCensusFV2Inverse

def size (m : Nat) := 4 + Nat.clog 2 m * 2

def base (m : Nat) : Data (size m) := data (size m) (by unfold size; omega)

def encode {b : Nat} (D : Data b) (x : D.F) : Vec b :=
  fun i => bit (D.coords x i)

theorem encode_injective {b : Nat} (D : Data b) : Function.Injective (encode D) := by
  intro x y h
  let _ := D.field
  apply D.coords.injective
  funext i
  exact (show ∀ a b : ZMod 2, bit a = bit b → a = b by decide) _ _ (congrFun h i)

theorem encode_add {b : Nat} (D : Data b) :
    letI := D.field
    ∀ x y, encode D (x+y) = plus (encode D x) (encode D y) := by
  let _ := D.field
  intro x y
  funext i
  simp only [encode, map_add, Pi.add_apply, bit_sum, plus]

def maps (m : Nat) (D : Data (size m)) : Raw :=
  letI := D.field
  letI := D.dec
  construct m (List.ofFn D.index) (pack (encode D))

theorem maps_spec (m : Nat) (hm : 1 < m) (D : Data (size m)) :
    Spread (maps m D) m (width m) (scale m ^ 4) (scale m ^ 3) ∧
      ∀ n, (maps m D n).length = count m := by
  let _ := D.field
  let _ := D.dec
  let _ := D.finite
  have q : Fintype.card D.F = count m := by
    rw [← Fintype.card_congr D.index, Fintype.card_fin]
    unfold size count scale
    rw [pow_add, pow_mul]
    rfl
  apply construct_spec D.two m hm q (List.ofFn D.index) _
    (List.nodup_ofFn.mpr D.index.injective) _ (pack_injective _ (encode_injective D))
  · intro x y
    funext i
    exact congrFun (encode_add D _ _) _
  · intro x
    exact List.mem_ofFn.mpr (D.index.surjective x)

def tables (m : Nat) : Raw := maps m (base m)

theorem tables_spec (m : Nat) (hm : 1 < m) :
    Spread (tables m) m (width m) (scale m ^ 4) (scale m ^ 3) ∧
      ∀ n, (tables m n).length = count m := maps_spec m hm _

theorem completed (m : Nat) (hm : 1 < m) :
    let R := tables m
    ∀ n ≤ m, ∀ hp : width m ≤ n,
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
  let R := tables m
  obtain ⟨spread,len⟩ := tables_spec m hm
  refine fun n hn hp => ⟨len n,?_,?_⟩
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
        unfold R at e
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

def search (C : CircuitList) (s : List Bool) : Option (List Bool) :=
  if h : 1 < budget s then
    let m := budget s
    let R := tables m
    reconstruct C s (width m) (scale m ^ 4) (scale m ^ 3)
      (projections R m _ _ _ (tables_spec m h).1) (inverses R (width m))
  else none

theorem search_spec (C : CircuitList) (cover : Covers C) (s : List Bool) :
    (∀ w, search C s = some w → ValidWitness s w ∧ w.length ≤ s.length) ∧
      (search C s = none ↔ ¬ SAT s) := by
  unfold search
  split
  next h =>
    obtain ⟨hp,hd,hle,_⟩ := parameter_bounds _ h
    exact raw_reconstruction C cover s _ _ _ _ (tables_spec _ h).1 hp hd hle
  next h =>
    have nil : s = [] := by
      unfold budget at h
      exact List.length_eq_zero_iff.mp (by omega)
    subst s
    have no : ¬ SAT [] := by
      rintro ⟨n,cs,_,eq,_⟩
      simp [ProjectedCensusFV8D.encodeCNF,ProjectedCensusFV8C.encodeNat] at eq
    simp [no]

end ProjectedCensusFV2Uniform

#print axioms ProjectedCensusFV2Uniform.size
#print axioms ProjectedCensusFV2Uniform.base
#print axioms ProjectedCensusFV2Uniform.encode
#print axioms ProjectedCensusFV2Uniform.encode_injective
#print axioms ProjectedCensusFV2Uniform.encode_add
#print axioms ProjectedCensusFV2Uniform.maps
#print axioms ProjectedCensusFV2Uniform.maps_spec
#print axioms ProjectedCensusFV2Uniform.tables
#print axioms ProjectedCensusFV2Uniform.tables_spec
#print axioms ProjectedCensusFV2Uniform.completed
#print axioms ProjectedCensusFV2Uniform.search
#print axioms ProjectedCensusFV2Uniform.search_spec
