module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Card

@[expose] public section

namespace ProjectedCensusFV2BinaryBase

abbrev BinaryField := ZMod 2

abbrev Coordinates (n : Nat) := Fin n → ZMod 2

def encode (x : BinaryField) : Coordinates 1 :=
  fun _ => x

def decode (x : Coordinates 1) : BinaryField :=
  x 0

theorem decode_encode (x : BinaryField) :
    decode (encode x) = x := by
  rfl

theorem encode_decode (x : Coordinates 1) :
    encode (decode x) = x := by
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  rfl

def coordinateEquiv : BinaryField ≃+ Coordinates 1 where
  toFun := encode
  invFun := decode
  left_inv := decode_encode
  right_inv := encode_decode
  map_add' := by
    intro x y
    rfl

theorem encode_injective :
    Function.Injective encode :=
  coordinateEquiv.injective

theorem encode_surjective :
    Function.Surjective encode :=
  coordinateEquiv.surjective

theorem encode_zero :
    encode 0 = 0 := by
  rfl

theorem encode_add (x y : BinaryField) :
    encode (x + y) = encode x + encode y := by
  rfl

theorem binary_card :
    Fintype.card BinaryField = 2 := by
  exact ZMod.card 2

theorem characteristic_two :
    (1 : BinaryField) + 1 = 0 := by
  decide

def enumerate : List BinaryField :=
  [0, 1]

theorem enumerate_length :
    enumerate.length = 2 := by
  rfl

theorem enumerate_nodup :
    enumerate.Nodup := by
  decide

theorem enumerate_complete (x : BinaryField) :
    x ∈ enumerate := by
  have h : ∀ y : BinaryField, y ∈ enumerate := by
    decide
  exact h x

def artin (x : BinaryField) : BinaryField :=
  x ^ 2 + x

theorem artin_zero (x : BinaryField) :
    artin x = 0 := by
  have h : ∀ y : BinaryField, artin y = 0 := by
    decide
  exact h x

theorem parameter_outside :
    ∀ x : BinaryField, artin x ≠ 1 := by
  intro x
  rw [artin_zero]
  exact zero_ne_one

theorem base_cardinality :
    Fintype.card BinaryField = 2 ^ (2 ^ 0 : Nat) := by
  simpa using binary_card

end ProjectedCensusFV2BinaryBase

#print axioms ProjectedCensusFV2BinaryBase.decode_encode
#print axioms ProjectedCensusFV2BinaryBase.encode_decode
#print axioms ProjectedCensusFV2BinaryBase.encode_injective
#print axioms ProjectedCensusFV2BinaryBase.encode_surjective
#print axioms ProjectedCensusFV2BinaryBase.encode_zero
#print axioms ProjectedCensusFV2BinaryBase.encode_add
#print axioms ProjectedCensusFV2BinaryBase.binary_card
#print axioms ProjectedCensusFV2BinaryBase.characteristic_two
#print axioms ProjectedCensusFV2BinaryBase.enumerate_length
#print axioms ProjectedCensusFV2BinaryBase.enumerate_nodup
#print axioms ProjectedCensusFV2BinaryBase.enumerate_complete
#print axioms ProjectedCensusFV2BinaryBase.artin_zero
#print axioms ProjectedCensusFV2BinaryBase.parameter_outside
#print axioms ProjectedCensusFV2BinaryBase.base_cardinality
