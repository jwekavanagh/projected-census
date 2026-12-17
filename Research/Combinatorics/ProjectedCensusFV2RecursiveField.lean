module
public import Mathlib.Algebra.Field.ZMod
public import Research.Combinatorics.ProjectedCensusFV2BinaryBase
public import Research.Combinatorics.ProjectedCensusFV2QuadraticField

@[expose] public section

namespace ProjectedCensusFV2RecursiveField

open ProjectedCensusFV2Quadratic
open ProjectedCensusFV2QuadraticField

section Step

variable {F : Type} [Field F]

theorem field_add_coherence
    (h : (1 : F) + 1 = 0)
    (a : F)
    (outside : ∀ t : F, t ^ 2 + t ≠ a)
    (x y : Extension a) :
    letI : Field (Extension a) := extensionField h a outside
    toPair (x + y) = qadd (toPair x) (toPair y) := by
  rfl

theorem field_mul_coherence
    (h : (1 : F) + 1 = 0)
    (a : F)
    (outside : ∀ t : F, t ^ 2 + t ≠ a)
    (x y : Extension a) :
    letI : Field (Extension a) := extensionField h a outside
    toPair (x * y) = qmul a (toPair x) (toPair y) := by
  rfl

theorem field_inv_coherence
    (h : (1 : F) + 1 = 0)
    (a : F)
    (outside : ∀ t : F, t ^ 2 + t ≠ a)
    (x : Extension a) :
    letI : Field (Extension a) := extensionField h a outside
    toPair x⁻¹ = qinv a (toPair x) := by
  rfl

theorem field_zero_coherence
    (h : (1 : F) + 1 = 0)
    (a : F)
    (outside : ∀ t : F, t ^ 2 + t ≠ a) :
    letI : Field (Extension a) := extensionField h a outside
    toPair (0 : Extension a) = qzero := by
  rfl

theorem field_one_coherence
    (h : (1 : F) + 1 = 0)
    (a : F)
    (outside : ∀ t : F, t ^ 2 + t ≠ a) :
    letI : Field (Extension a) := extensionField h a outside
    toPair (1 : Extension a) = qone := by
  rfl

theorem field_characteristic_two
    (h : (1 : F) + 1 = 0)
    (a : F)
    (outside : ∀ t : F, t ^ 2 + t ≠ a) :
    letI : Field (Extension a) := extensionField h a outside
    (1 : Extension a) + 1 = 0 := by
  exact extension_characteristic_two h a

def nextParameter (a : F) : Extension a :=
  ofPair (0, a)

theorem nextParameter_pair (a : F) :
    toPair (nextParameter a) = (0, a) := by
  rfl

theorem artin_second_coordinate
    (h : (1 : F) + 1 = 0)
    (a : F)
    (outside : ∀ t : F, t ^ 2 + t ≠ a)
    (x : Extension a) :
    letI : Field (Extension a) := extensionField h a outside
    (toPair (x ^ 2 + x)).2 =
      (toPair x).2 ^ 2 + (toPair x).2 := by
  letI : Field (Extension a) := extensionField h a outside
  have hs :
      x ^ 2 = x * x := pow_two x
  rw [hs]
  change
    (qadd (qmul a (toPair x) (toPair x)) (toPair x)).2 =
      (toPair x).2 ^ 2 + (toPair x).2
  change
    (toPair x).1 * (toPair x).2 +
      (toPair x).2 * (toPair x).1 +
      (toPair x).2 * (toPair x).2 +
      (toPair x).2 =
    (toPair x).2 ^ 2 + (toPair x).2
  have hc :
      (toPair x).1 * (toPair x).2 +
        (toPair x).2 * (toPair x).1 = 0 := by
    rw [_root_.mul_comm (toPair x).2 (toPair x).1]
    exact char_two_add h _
  rw [hc, zero_add, pow_two]

theorem nextParameter_outside
    (h : (1 : F) + 1 = 0)
    (a : F)
    (outside : ∀ t : F, t ^ 2 + t ≠ a) :
    letI : Field (Extension a) := extensionField h a outside
    ∀ x : Extension a, x ^ 2 + x ≠ nextParameter a := by
  letI : Field (Extension a) := extensionField h a outside
  intro x hx
  have hs := congrArg
    (fun z : Extension a => (toPair z).2) hx
  rw [artin_second_coordinate h a outside x] at hs
  change (toPair x).2 ^ 2 + (toPair x).2 = a at hs
  exact outside (toPair x).2 hs

end Step

structure FieldLevel where
  Carrier : Type
  field : Field Carrier
  finite : Fintype Carrier
  characteristicTwo :
    letI : Field Carrier := field
    (1 : Carrier) + 1 = 0
  parameter : Carrier
  outside :
    letI : Field Carrier := field
    ∀ x : Carrier, x ^ 2 + x ≠ parameter

def baseLevel : FieldLevel where
  Carrier := ProjectedCensusFV2BinaryBase.BinaryField
  field := inferInstance
  finite := inferInstance
  characteristicTwo :=
    ProjectedCensusFV2BinaryBase.characteristic_two
  parameter := 1
  outside := by
    intro x
    exact ProjectedCensusFV2BinaryBase.parameter_outside x

def nextLevel (L : FieldLevel) : FieldLevel := by
  letI : Field L.Carrier := L.field
  letI : Fintype L.Carrier := L.finite
  exact {
    Carrier := Extension L.parameter
    field := extensionField
      L.characteristicTwo L.parameter L.outside
    finite := inferInstance
    characteristicTwo := field_characteristic_two
      L.characteristicTwo L.parameter L.outside
    parameter := nextParameter L.parameter
    outside := nextParameter_outside
      L.characteristicTwo L.parameter L.outside
  }

def tower : Nat → FieldLevel
  | 0 => baseLevel
  | n + 1 => nextLevel (tower n)

def levelCard (L : FieldLevel) : Nat :=
  @Fintype.card L.Carrier L.finite

theorem baseLevel_card :
    levelCard baseLevel = 2 := by
  exact ProjectedCensusFV2BinaryBase.binary_card

theorem nextLevel_card (L : FieldLevel) :
    levelCard (nextLevel L) =
      levelCard L * levelCard L := by
  letI : Field L.Carrier := L.field
  letI : Fintype L.Carrier := L.finite
  change
    Fintype.card (Extension L.parameter) =
      Fintype.card L.Carrier * Fintype.card L.Carrier
  calc
    _ = Fintype.card (L.Carrier × L.Carrier) :=
      Fintype.card_congr (pairEquiv L.parameter)
    _ = _ := Fintype.card_prod _ _

def expectedCard : Nat → Nat
  | 0 => 2
  | n + 1 => expectedCard n * expectedCard n

theorem tower_card (n : Nat) :
    levelCard (tower n) = expectedCard n := by
  induction n with
  | zero =>
      exact baseLevel_card
  | succ n ih =>
      change
        levelCard (nextLevel (tower n)) =
          expectedCard n * expectedCard n
      rw [nextLevel_card, ih]

theorem expectedCard_closed (n : Nat) :
    expectedCard n = (2 : Nat) ^ ((2 : Nat) ^ n) := by
  induction n with
  | zero =>
      decide
  | succ n ih =>
      change
        expectedCard n * expectedCard n =
          (2 : Nat) ^ ((2 : Nat) ^ (n + 1))
      rw [ih, ← pow_add, pow_succ]
      congr 1
      omega

theorem tower_exact_card (n : Nat) :
    levelCard (tower n) = (2 : Nat) ^ ((2 : Nat) ^ n) := by
  rw [tower_card, expectedCard_closed]

theorem tower_characteristic_two (n : Nat) :
    let L := tower n
    letI : Field L.Carrier := L.field
    (1 : L.Carrier) + 1 = 0 := by
  exact (tower n).characteristicTwo

theorem tower_parameter_outside (n : Nat) :
    let L := tower n
    letI : Field L.Carrier := L.field
    ∀ x : L.Carrier, x ^ 2 + x ≠ L.parameter := by
  exact (tower n).outside

end ProjectedCensusFV2RecursiveField

#print axioms ProjectedCensusFV2RecursiveField.field_add_coherence
#print axioms ProjectedCensusFV2RecursiveField.field_mul_coherence
#print axioms ProjectedCensusFV2RecursiveField.field_inv_coherence
#print axioms ProjectedCensusFV2RecursiveField.field_zero_coherence
#print axioms ProjectedCensusFV2RecursiveField.field_one_coherence
#print axioms ProjectedCensusFV2RecursiveField.field_characteristic_two
#print axioms ProjectedCensusFV2RecursiveField.nextParameter
#print axioms ProjectedCensusFV2RecursiveField.nextParameter_pair
#print axioms ProjectedCensusFV2RecursiveField.artin_second_coordinate
#print axioms ProjectedCensusFV2RecursiveField.nextParameter_outside
#print axioms ProjectedCensusFV2RecursiveField.baseLevel
#print axioms ProjectedCensusFV2RecursiveField.nextLevel
#print axioms ProjectedCensusFV2RecursiveField.tower
#print axioms ProjectedCensusFV2RecursiveField.baseLevel_card
#print axioms ProjectedCensusFV2RecursiveField.nextLevel_card
#print axioms ProjectedCensusFV2RecursiveField.tower_card
#print axioms ProjectedCensusFV2RecursiveField.expectedCard_closed
#print axioms ProjectedCensusFV2RecursiveField.tower_exact_card
#print axioms ProjectedCensusFV2RecursiveField.tower_characteristic_two
#print axioms ProjectedCensusFV2RecursiveField.tower_parameter_outside
