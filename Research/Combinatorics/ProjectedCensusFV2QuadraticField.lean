module
public import Research.Combinatorics.ProjectedCensusFV2Quadratic
public import Mathlib.Algebra.Field.Basic

@[expose] public section

namespace ProjectedCensusFV2QuadraticField

open ProjectedCensusFV2Quadratic

variable {F : Type} [Field F]

structure Extension (a : F) where
  re : F
  im : F
  deriving DecidableEq

def toPair {a : F} (x : Extension a) : F × F :=
  (x.re, x.im)

def ofPair {a : F} (x : F × F) : Extension a :=
  ⟨x.1, x.2⟩

theorem toPair_ofPair {a : F} (x : F × F) :
    toPair (ofPair (a := a) x) = x := by
  cases x
  rfl

theorem ofPair_toPair {a : F} (x : Extension a) :
    ofPair (toPair x) = x := by
  cases x
  rfl

def pairEquiv (a : F) : Extension a ≃ (F × F) where
  toFun := toPair
  invFun := ofPair
  left_inv := ofPair_toPair
  right_inv := toPair_ofPair

theorem toPair_injective (a : F) :
    Function.Injective (toPair : Extension a → F × F) :=
  (pairEquiv a).injective

instance (a : F) : Zero (Extension a) :=
  ⟨ofPair qzero⟩

instance (a : F) : One (Extension a) :=
  ⟨ofPair qone⟩

instance (a : F) : Add (Extension a) :=
  ⟨fun x y => ofPair (qadd (toPair x) (toPair y))⟩

instance (a : F) : Mul (Extension a) :=
  ⟨fun x y => ofPair (qmul a (toPair x) (toPair y))⟩

instance (a : F) : Neg (Extension a) :=
  ⟨fun x => x⟩

instance (a : F) : Inv (Extension a) :=
  ⟨fun x => ofPair (qinv a (toPair x))⟩

theorem pair_zero (a : F) :
    toPair (0 : Extension a) = qzero := by
  rfl

theorem pair_one (a : F) :
    toPair (1 : Extension a) = qone := by
  rfl

theorem pair_add {a : F} (x y : Extension a) :
    toPair (x + y) = qadd (toPair x) (toPair y) := by
  rfl

theorem pair_mul {a : F} (x y : Extension a) :
    toPair (x * y) = qmul a (toPair x) (toPair y) := by
  rfl

theorem pair_inv {a : F} (x : Extension a) :
    toPair x⁻¹ = qinv a (toPair x) := by
  rfl

theorem extension_add_assoc {a : F}
    (x y z : Extension a) :
    (x + y) + z = x + (y + z) := by
  apply toPair_injective a
  exact ProjectedCensusFV2Quadratic.add_assoc
    (toPair x) (toPair y) (toPair z)

theorem extension_add_comm {a : F}
    (x y : Extension a) :
    x + y = y + x := by
  apply toPair_injective a
  exact ProjectedCensusFV2Quadratic.add_comm
    (toPair x) (toPair y)

theorem extension_add_zero {a : F}
    (x : Extension a) :
    x + 0 = x := by
  apply toPair_injective a
  exact ProjectedCensusFV2Quadratic.add_zero (toPair x)

theorem extension_zero_add {a : F}
    (x : Extension a) :
    0 + x = x := by
  rw [extension_add_comm, extension_add_zero]

theorem extension_neg_add
    (h : (1 : F) + 1 = 0)
    {a : F} (x : Extension a) :
    -x + x = 0 := by
  apply toPair_injective a
  exact ProjectedCensusFV2Quadratic.add_self h (toPair x)

theorem extension_mul_assoc {a : F}
    (x y z : Extension a) :
    (x * y) * z = x * (y * z) := by
  apply toPair_injective a
  exact ProjectedCensusFV2Quadratic.mul_assoc
    a (toPair x) (toPair y) (toPair z)

theorem extension_mul_comm {a : F}
    (x y : Extension a) :
    x * y = y * x := by
  apply toPair_injective a
  exact ProjectedCensusFV2Quadratic.mul_comm
    a (toPair x) (toPair y)

theorem extension_mul_one {a : F}
    (x : Extension a) :
    x * 1 = x := by
  apply toPair_injective a
  exact ProjectedCensusFV2Quadratic.mul_one a (toPair x)

theorem extension_one_mul {a : F}
    (x : Extension a) :
    1 * x = x := by
  rw [extension_mul_comm, extension_mul_one]

theorem extension_mul_zero {a : F}
    (x : Extension a) :
    x * 0 = 0 := by
  apply toPair_injective a
  exact ProjectedCensusFV2Quadratic.mul_zero a (toPair x)

theorem extension_zero_mul {a : F}
    (x : Extension a) :
    0 * x = 0 := by
  rw [extension_mul_comm, extension_mul_zero]

theorem extension_left_distrib {a : F}
    (x y z : Extension a) :
    x * (y + z) = x * y + x * z := by
  apply toPair_injective a
  exact ProjectedCensusFV2Quadratic.mul_add
    a (toPair x) (toPair y) (toPair z)

theorem extension_right_distrib {a : F}
    (x y z : Extension a) :
    (x + y) * z = x * z + y * z := by
  calc
    _ = z * (x + y) := extension_mul_comm _ _
    _ = z * x + z * y := extension_left_distrib _ _ _
    _ = x * z + y * z := by
      rw [extension_mul_comm z x, extension_mul_comm z y]

theorem extension_zero_ne_one (a : F) :
    (0 : Extension a) ≠ 1 := by
  intro h
  exact ProjectedCensusFV2Quadratic.zero_ne_one
    (congrArg toPair h)

theorem extension_inv_zero (a : F) :
    (0 : Extension a)⁻¹ = 0 := by
  apply toPair_injective a
  change qinv a (qzero : Pair F) = qzero
  apply Prod.ext
  · simp [qinv, qnorm, qzero]
  · simp [qinv, qnorm, qzero]

theorem extension_mul_inv_cancel
    (h : (1 : F) + 1 = 0)
    (a : F)
    (outside : ∀ t : F, t ^ 2 + t ≠ a)
    (x : Extension a)
    (hx : x ≠ 0) :
    x * x⁻¹ = 1 := by
  apply toPair_injective a
  apply ProjectedCensusFV2Quadratic.inverse_correct h a outside
  intro hp
  apply hx
  apply toPair_injective a
  exact hp

theorem extension_characteristic_two
    (h : (1 : F) + 1 = 0) (a : F) :
    (1 : Extension a) + 1 = 0 := by
  apply toPair_injective a
  exact ProjectedCensusFV2Quadratic.add_self h qone

-- Assemble the verified operations into a commutative ring.

def extensionRing
    (h : (1 : F) + 1 = 0)
    (a : F) : CommRing (Extension a) where
  add_assoc := extension_add_assoc
  zero_add := extension_zero_add
  add_zero := extension_add_zero
  neg_add_cancel := extension_neg_add h
  add_comm := extension_add_comm
  mul_assoc := extension_mul_assoc
  one_mul := extension_one_mul
  mul_one := extension_mul_one
  zero_mul := extension_zero_mul
  mul_zero := extension_mul_zero
  left_distrib := extension_left_distrib
  right_distrib := extension_right_distrib
  mul_comm := extension_mul_comm
  nsmul := nsmulRec
  zsmul := zsmulRec

-- Assemble the field using the explicit inverse operation.

def extensionField
    (h : (1 : F) + 1 = 0)
    (a : F)
    (outside : ∀ t : F, t ^ 2 + t ≠ a) :
    Field (Extension a) := by
  letI : CommRing (Extension a) := extensionRing h a
  exact {
    (extensionRing h a) with
    inv := fun x => ofPair (qinv a (toPair x))
    inv_zero := extension_inv_zero a
    mul_inv_cancel := extension_mul_inv_cancel h a outside
    exists_pair_ne := ⟨0, 1, extension_zero_ne_one a⟩
    div := fun x y => x * y⁻¹
    div_eq_mul_inv := fun _ _ => rfl
    nnqsmul := _
    qsmul := _
  }

instance (a : F) [Fintype F] : Fintype (Extension a) :=
  Fintype.ofEquiv (F × F) (pairEquiv a).symm

theorem extension_cardinality
    (a : F) [Fintype F] :
    Fintype.card (Extension a) =
      Fintype.card F ^ 2 := by
  calc
    _ = Fintype.card (F × F) :=
      Fintype.card_congr (pairEquiv a)
    _ = _ := ProjectedCensusFV2Quadratic.extension_card

theorem field_exists
    (h : (1 : F) + 1 = 0)
    (a : F)
    (outside : ∀ t : F, t ^ 2 + t ≠ a) :
    Nonempty (Field (Extension a)) :=
  ⟨extensionField h a outside⟩

end ProjectedCensusFV2QuadraticField

#print axioms ProjectedCensusFV2QuadraticField.toPair_ofPair
#print axioms ProjectedCensusFV2QuadraticField.ofPair_toPair
#print axioms ProjectedCensusFV2QuadraticField.pairEquiv
#print axioms ProjectedCensusFV2QuadraticField.toPair_injective
#print axioms ProjectedCensusFV2QuadraticField.pair_zero
#print axioms ProjectedCensusFV2QuadraticField.pair_one
#print axioms ProjectedCensusFV2QuadraticField.pair_add
#print axioms ProjectedCensusFV2QuadraticField.pair_mul
#print axioms ProjectedCensusFV2QuadraticField.pair_inv
#print axioms ProjectedCensusFV2QuadraticField.extension_add_assoc
#print axioms ProjectedCensusFV2QuadraticField.extension_add_comm
#print axioms ProjectedCensusFV2QuadraticField.extension_add_zero
#print axioms ProjectedCensusFV2QuadraticField.extension_zero_add
#print axioms ProjectedCensusFV2QuadraticField.extension_neg_add
#print axioms ProjectedCensusFV2QuadraticField.extension_mul_assoc
#print axioms ProjectedCensusFV2QuadraticField.extension_mul_comm
#print axioms ProjectedCensusFV2QuadraticField.extension_mul_one
#print axioms ProjectedCensusFV2QuadraticField.extension_one_mul
#print axioms ProjectedCensusFV2QuadraticField.extension_mul_zero
#print axioms ProjectedCensusFV2QuadraticField.extension_zero_mul
#print axioms ProjectedCensusFV2QuadraticField.extension_left_distrib
#print axioms ProjectedCensusFV2QuadraticField.extension_right_distrib
#print axioms ProjectedCensusFV2QuadraticField.extension_zero_ne_one
#print axioms ProjectedCensusFV2QuadraticField.extension_inv_zero
#print axioms ProjectedCensusFV2QuadraticField.extension_mul_inv_cancel
#print axioms ProjectedCensusFV2QuadraticField.extension_characteristic_two
#print axioms ProjectedCensusFV2QuadraticField.extensionRing
#print axioms ProjectedCensusFV2QuadraticField.extensionField
#print axioms ProjectedCensusFV2QuadraticField.extension_cardinality
#print axioms ProjectedCensusFV2QuadraticField.field_exists
