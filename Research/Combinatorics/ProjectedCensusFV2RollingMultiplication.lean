import Research.Combinatorics.ProjectedCensusFV2OperationalShift

set_option autoImplicit false

namespace ProjectedCensusFV2RollingMultiplication

open ProjectedCensusFV2Search
open ProjectedCensusFV2OperationalAddition
open ProjectedCensusFV2OperationalShift
open ProjectedCensusFV2ShiftCost

variable {b : Nat}

/-- Select the multiplicand or the zero vector. -/
def selectTerm (c : ZMod 2) (x : Bits b) : Bits b :=
  if c = 0 then 0 else x

theorem selectTerm_zero (x : Bits b) :
    selectTerm 0 x = 0 := by
  simp [selectTerm]

theorem selectTerm_one (x : Bits b) :
    selectTerm 1 x = x := by
  simp [selectTerm]

/-- Update the rolling accumulator using the
    verified operational addition primitive. -/
def updateAccumulator
    (a x : Bits b) (c : ZMod 2) : Bits b :=
  operationalFieldAdd a (selectTerm c x)

theorem updateAccumulator_correct
    (a x : Bits b) (c : ZMod 2) :
    updateAccumulator a x c =
      a + selectTerm c x := by
  unfold updateAccumulator
  rw [operationalFieldAdd_correct]

theorem updateAccumulator_zero
    (a x : Bits b) :
    updateAccumulator a x 0 = a := by
  rw [updateAccumulator_correct, selectTerm_zero, add_zero]

theorem updateAccumulator_one
    (a x : Bits b) :
    updateAccumulator a x 1 = a + x := by
  rw [updateAccumulator_correct, selectTerm_one]

/-- Tail-recursive arithmetic specification.

    The state consists of the current multiplicand,
    the accumulator, and the unprocessed multiplier.

    This is not yet a local-transition machine. -/
def rollingMultiply (z : Bits b) :
    (n : Nat) → Bits b → Bits n → Bits b → Bits b
  | 0, _, _, a => a
  | n + 1, x, y, a =>
    rollingMultiply z n
      (operationalFieldShift z x)
      (fun j => y j.succ)
      (updateAccumulator a x (y 0))

theorem rollingMultiply_zero
    (z x a : Bits b) (y : Bits 0) :
    rollingMultiply z 0 x y a = a := by
  rfl

theorem rollingMultiply_succ
    (z x a : Bits b) (n : Nat)
    (y : Bits (n + 1)) :
    rollingMultiply z (n + 1) x y a =
      rollingMultiply z n
        (operationalFieldShift z x)
        (fun j => y j.succ)
        (updateAccumulator a x (y 0)) := by
  rfl

/-- Main invariant, valid for every accumulator and
    every remaining multiplier width.

    No irreducibility or positive-width assumption
    is needed for this arithmetic correspondence. -/
theorem rollingMultiply_invariant
    (z : Bits b) (n : Nat)
    (x : Bits b) (y : Bits n) (a : Bits b) :
    rollingMultiply z n x y a =
      a + ProjectedCensusFV2Shift.multiply z n x y := by
  induction n generalizing x a with
  | zero =>
    simp [rollingMultiply, ProjectedCensusFV2Shift.multiply]
  | succ n ih =>
    rw [rollingMultiply_succ, ih]
    rw [operationalFieldShift_correct,
      updateAccumulator_correct]
    rw [ProjectedCensusFV2Shift.multiply,
      ProjectedCensusFV2Shift.cache_eq]
    unfold selectTerm
    exact add_assoc _ _ _

theorem rollingMultiply_from_zero
    (z : Bits b) (n : Nat)
    (x : Bits b) (y : Bits n) :
    rollingMultiply z n x y 0 =
      ProjectedCensusFV2Shift.multiply z n x y := by
  rw [rollingMultiply_invariant, zero_add]

/-- Complete rolling multiplication. -/
def rollingMul (z x y : Bits b) : Bits b :=
  rollingMultiply z b x y 0

theorem rollingMul_correct (z x y : Bits b) :
    rollingMul z x y =
      ProjectedCensusFV2Shift.mul z x y := by
  unfold rollingMul ProjectedCensusFV2Shift.mul
  exact rollingMultiply_from_zero z b x y

theorem rollingMul_counted (z x y : Bits b) :
    rollingMul z x y = (countedMul z x y).1 := by
  rw [rollingMul_correct, countedMul_value]

theorem rollingMul_serialized (z x y : Bits b) :
    serialize (rollingMul z x y) =
      serialize (ProjectedCensusFV2Shift.mul z x y) := by
  rw [rollingMul_correct]

theorem rollingMul_counted_serialized (z x y : Bits b) :
    serialize (rollingMul z x y) =
      serialize (countedMul z x y).1 := by
  rw [rollingMul_counted]

theorem rollingMul_serialized_width (z x y : Bits b) :
    (serialize (rollingMul z x y)).length = b := by
  exact serialize_length _

/-- Number of arithmetic rounds in the recursive
    specification, not machine execution time. -/
def arithmeticRounds : Nat → Nat
  | 0 => 0
  | n + 1 => arithmeticRounds n + 1

theorem arithmeticRounds_eq (n : Nat) :
    arithmeticRounds n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [arithmeticRounds, ih]

/-- Sum of the separately verified local execution
    horizons for one addition and one shift.

    This deliberately excludes machine composition,
    selection, copying, initialization, and extraction. -/
def primitiveRoundHorizon (b : Nat) : Nat :=
  (b + 1) + (3 * b + 3)

theorem primitiveRoundHorizon_eq (b : Nat) :
    primitiveRoundHorizon b = 4 * b + 4 := by
  unfold primitiveRoundHorizon
  omega

def primitiveHorizonSum (b n : Nat) : Nat :=
  arithmeticRounds n * primitiveRoundHorizon b

theorem primitiveHorizonSum_eq (b n : Nat) :
    primitiveHorizonSum b n = n * (4 * b + 4) := by
  rw [primitiveHorizonSum, arithmeticRounds_eq,
    primitiveRoundHorizon_eq]

theorem primitiveHorizonSum_full (b : Nat) :
    primitiveHorizonSum b b = 4 * b^2 + 4 * b := by
  rw [primitiveHorizonSum_eq]
  ring

theorem primitiveHorizonSum_quadratic
    (b : Nat) (hb : 1 ≤ b) :
    primitiveHorizonSum b b ≤ 8 * b^2 := by
  rw [primitiveHorizonSum_full]
  have h : b ≤ b * b := by
    simpa using Nat.mul_le_mul_left b hb
  nlinarith

/-- Algebraic correspondence and primitive-horizon
    accounting only. No composed machine bound. -/
theorem rollingMul_correct_primitiveHorizon
    (z x y : Bits b) :
    rollingMul z x y = (countedMul z x y).1 ∧
    (serialize (rollingMul z x y)).length = b ∧
    primitiveHorizonSum b b = 4 * b^2 + 4 * b := by
  exact ⟨rollingMul_counted z x y,
    rollingMul_serialized_width z x y,
    primitiveHorizonSum_full b⟩

end ProjectedCensusFV2RollingMultiplication

#print axioms ProjectedCensusFV2RollingMultiplication.selectTerm
#print axioms ProjectedCensusFV2RollingMultiplication.selectTerm_zero
#print axioms ProjectedCensusFV2RollingMultiplication.selectTerm_one
#print axioms ProjectedCensusFV2RollingMultiplication.updateAccumulator
#print axioms ProjectedCensusFV2RollingMultiplication.updateAccumulator_correct
#print axioms ProjectedCensusFV2RollingMultiplication.updateAccumulator_zero
#print axioms ProjectedCensusFV2RollingMultiplication.updateAccumulator_one
#print axioms ProjectedCensusFV2RollingMultiplication.rollingMultiply
#print axioms ProjectedCensusFV2RollingMultiplication.rollingMultiply_zero
#print axioms ProjectedCensusFV2RollingMultiplication.rollingMultiply_succ
#print axioms ProjectedCensusFV2RollingMultiplication.rollingMultiply_invariant
#print axioms ProjectedCensusFV2RollingMultiplication.rollingMultiply_from_zero
#print axioms ProjectedCensusFV2RollingMultiplication.rollingMul
#print axioms ProjectedCensusFV2RollingMultiplication.rollingMul_correct
#print axioms ProjectedCensusFV2RollingMultiplication.rollingMul_counted
#print axioms ProjectedCensusFV2RollingMultiplication.rollingMul_serialized
#print axioms ProjectedCensusFV2RollingMultiplication.rollingMul_counted_serialized
#print axioms ProjectedCensusFV2RollingMultiplication.rollingMul_serialized_width
#print axioms ProjectedCensusFV2RollingMultiplication.arithmeticRounds
#print axioms ProjectedCensusFV2RollingMultiplication.arithmeticRounds_eq
#print axioms ProjectedCensusFV2RollingMultiplication.primitiveRoundHorizon
#print axioms ProjectedCensusFV2RollingMultiplication.primitiveRoundHorizon_eq
#print axioms ProjectedCensusFV2RollingMultiplication.primitiveHorizonSum
#print axioms ProjectedCensusFV2RollingMultiplication.primitiveHorizonSum_eq
#print axioms ProjectedCensusFV2RollingMultiplication.primitiveHorizonSum_full
#print axioms ProjectedCensusFV2RollingMultiplication.primitiveHorizonSum_quadratic
#print axioms ProjectedCensusFV2RollingMultiplication.rollingMul_correct_primitiveHorizon
