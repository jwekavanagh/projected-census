module
public import Research.Combinatorics.ProjectedCensusFV2RecursiveField
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.Basic

@[expose] public section

namespace ProjectedCensusFV2Enumeration

open ProjectedCensusFV2QuadraticField
open ProjectedCensusFV2RecursiveField

section Product

variable {A B : Type}

def enumeratePairs (xs : List A) (ys : List B) :
    List (A × B) :=
  xs.flatMap fun x => ys.map fun y => (x, y)

theorem mem_enumeratePairs
    (xs : List A) (ys : List B) (a : A) (b : B) :
    (a, b) ∈ enumeratePairs xs ys ↔
      a ∈ xs ∧ b ∈ ys := by
  simp [enumeratePairs, List.mem_flatMap, List.mem_map]

theorem enumeratePairs_length
    (xs : List A) (ys : List B) :
    (enumeratePairs xs ys).length =
      xs.length * ys.length := by
  induction xs with
  | nil =>
      simp [enumeratePairs]
  | cons x xs ih =>
      simp [enumeratePairs, Nat.succ_mul] at ih ⊢
      omega

theorem enumeratePairs_complete
    (xs : List A) (ys : List B)
    (hx : ∀ x : A, x ∈ xs)
    (hy : ∀ y : B, y ∈ ys)
    (p : A × B) :
    p ∈ enumeratePairs xs ys := by
  rcases p with ⟨a, b⟩
  exact (mem_enumeratePairs xs ys a b).mpr
    ⟨hx a, hy b⟩

end Product

section ExtensionEnumeration

variable {F : Type} [Field F]

def enumerateExtension
    (a : F) (xs : List F) :
    List (Extension a) :=
  (enumeratePairs xs xs).map
    (fun p => ofPair p)

theorem enumerateExtension_length
    (a : F) (xs : List F) :
    (enumerateExtension a xs).length =
      xs.length * xs.length := by
  simp [enumerateExtension, enumeratePairs_length]

theorem enumerateExtension_complete
    (a : F) (xs : List F)
    (complete : ∀ x : F, x ∈ xs)
    (x : Extension a) :
    x ∈ enumerateExtension a xs := by
  apply List.mem_map.mpr
  refine ⟨toPair x, ?_, ?_⟩
  · exact enumeratePairs_complete
      xs xs complete complete (toPair x)
  · exact ofPair_toPair x

end ExtensionEnumeration

def enumerateLevel :
    (n : Nat) → List (tower n).Carrier
  | 0 =>
      ProjectedCensusFV2BinaryBase.enumerate
  | n + 1 => by
      let L := tower n
      letI : Field L.Carrier := L.field
      exact enumerateExtension
        L.parameter (enumerateLevel n)

theorem enumerateLevel_zero :
    enumerateLevel 0 =
      ProjectedCensusFV2BinaryBase.enumerate := by
  rfl

theorem enumerateLevel_length (n : Nat) :
    (enumerateLevel n).length =
      levelCard (tower n) := by
  induction n with
  | zero =>
      change
        ProjectedCensusFV2BinaryBase.enumerate.length =
          levelCard baseLevel
      rw [ProjectedCensusFV2BinaryBase.enumerate_length,
        baseLevel_card]
  | succ n ih =>
      let L := tower n
      letI : Field L.Carrier := L.field
      change
        (enumerateExtension
          L.parameter (enumerateLevel n)).length =
          levelCard (nextLevel L)
      rw [enumerateExtension_length, nextLevel_card]
      rw [ih]

theorem enumerateLevel_complete (n : Nat) :
    ∀ x : (tower n).Carrier,
      x ∈ enumerateLevel n := by
  induction n with
  | zero =>
      exact ProjectedCensusFV2BinaryBase.enumerate_complete
  | succ n ih =>
      let L := tower n
      letI : Field L.Carrier := L.field
      intro x
      change x ∈ enumerateExtension
        L.parameter (enumerateLevel n)
      exact enumerateExtension_complete
        L.parameter (enumerateLevel n) ih x

theorem enumerateLevel_exact_length (n : Nat) :
    (enumerateLevel n).length =
      (2 : Nat) ^ ((2 : Nat) ^ n) := by
  rw [enumerateLevel_length, tower_exact_card]

theorem complete_length_nodup
    {A : Type} [Fintype A] [DecidableEq A]
    (xs : List A)
    (complete : ∀ x : A, x ∈ xs)
    (length_eq : xs.length = Fintype.card A) :
    xs.Nodup := by
  have hu : xs.toFinset = Finset.univ := by
    ext x
    simp [complete x]
  have hc : xs.toFinset.card = xs.length := by
    rw [hu, Finset.card_univ, length_eq]
  exact?

theorem enumerateLevel_nodup (n : Nat) :
    (enumerateLevel n).Nodup := by
  let L := tower n
  letI : Fintype L.Carrier := L.finite
  classical
  apply complete_length_nodup
  · exact enumerateLevel_complete n
  · exact enumerateLevel_length n

theorem enumeration_contract (n : Nat) :
    (enumerateLevel n).Nodup ∧
    (∀ x : (tower n).Carrier,
      x ∈ enumerateLevel n) ∧
    (enumerateLevel n).length =
      (2 : Nat) ^ ((2 : Nat) ^ n) := by
  exact ⟨enumerateLevel_nodup n,
    enumerateLevel_complete n,
    enumerateLevel_exact_length n⟩

end ProjectedCensusFV2Enumeration

#print axioms ProjectedCensusFV2Enumeration.enumeratePairs
#print axioms ProjectedCensusFV2Enumeration.mem_enumeratePairs
#print axioms ProjectedCensusFV2Enumeration.enumeratePairs_length
#print axioms ProjectedCensusFV2Enumeration.enumeratePairs_complete
#print axioms ProjectedCensusFV2Enumeration.enumerateExtension
#print axioms ProjectedCensusFV2Enumeration.enumerateExtension_length
#print axioms ProjectedCensusFV2Enumeration.enumerateExtension_complete
#print axioms ProjectedCensusFV2Enumeration.enumerateLevel
#print axioms ProjectedCensusFV2Enumeration.enumerateLevel_zero
#print axioms ProjectedCensusFV2Enumeration.enumerateLevel_length
#print axioms ProjectedCensusFV2Enumeration.enumerateLevel_complete
#print axioms ProjectedCensusFV2Enumeration.enumerateLevel_exact_length
#print axioms ProjectedCensusFV2Enumeration.complete_length_nodup
#print axioms ProjectedCensusFV2Enumeration.enumerateLevel_nodup
#print axioms ProjectedCensusFV2Enumeration.enumeration_contract
