import Research.Combinatorics.ProjectedCensusFV2Shift
import Research.Combinatorics.ProjectedCensusFV2BinaryCost
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace ProjectedCensusFV2ShiftCost

open ProjectedCensusFV2Search
open ProjectedCensusFV2Hash
open ProjectedCensusFV2Shift

variable {b : Nat}

/--
Logical resource counters.

These count explicitly modeled arithmetic, coordinate
accesses, materialization, branch decisions, and
recursive multiplication stages.

They do not assert physical memory consumption,
constant-time indexing, or machine-level execution time.
-/
structure Cost where
  arithmetic : Nat
  reads : Nat
  writes : Nat
  branches : Nat
  stages : Nat
  deriving Repr, DecidableEq

def zeroCost : Cost :=
  ⟨0, 0, 0, 0, 0⟩

def combine (a c : Cost) : Cost :=
  ⟨a.arithmetic + c.arithmetic,
   a.reads + c.reads,
   a.writes + c.writes,
   a.branches + c.branches,
   a.stages + c.stages⟩

def total (c : Cost) : Nat :=
  c.arithmetic + c.reads + c.writes +
    c.branches + c.stages

theorem total_combine (a c : Cost) :
    total (combine a c) = total a + total c := by
  simp only [total, combine]
  omega

theorem total_zero :
    total zeroCost = 0 := by
  rfl

/-- Counted materialization of a coordinate function. -/
def countedCache (x : Bits b) : Bits b × Cost :=
  let a := Vector.ofFn x
  (fun i => a[i.val], ⟨0, b, b, 0, 0⟩)

theorem countedCache_value (x : Bits b) :
    (countedCache x).1 = cache x := by
  rfl

theorem countedCache_cost (x : Bits b) :
    (countedCache x).2 = ⟨0, b, b, 0, 0⟩ := by
  rfl

theorem countedCache_total (x : Bits b) :
    total (countedCache x).2 = 2*b := by
  simp [countedCache, total]
  omega

/-- One actual binary addition with its arithmetic counter. -/
def countedBitAdd (x y : ZMod 2) : ZMod 2 × Nat :=
  (x+y, 1)

theorem countedBitAdd_value (x y : ZMod 2) :
    (countedBitAdd x y).1 = x+y := by
  rfl

theorem countedBitAdd_cost (x y : ZMod 2) :
    (countedBitAdd x y).2 = 1 := by
  rfl

/-- One actual binary multiplication. -/
def countedBitMul (x y : ZMod 2) : ZMod 2 × Nat :=
  (x*y, 1)

theorem countedBitMul_value (x y : ZMod 2) :
    (countedBitMul x y).1 = x*y := by
  rfl

theorem countedBitMul_cost (x y : ZMod 2) :
    (countedBitMul x y).2 = 1 := by
  rfl

/-- One actual binary subtraction. -/
def countedBitSub (x y : ZMod 2) : ZMod 2 × Nat :=
  (x-y, 1)

theorem countedBitSub_value (x y : ZMod 2) :
    (countedBitSub x y).1 = x-y := by
  rfl

theorem countedBitSub_cost (x y : ZMod 2) :
    (countedBitSub x y).2 = 1 := by
  rfl

/--
Materialize the results of counted coordinate computations.
The arithmetic count is obtained from the computed entries.
-/
def countedVector
    (f : Fin b → ZMod 2 × Nat) : Bits b × Nat :=
  let a := Vector.ofFn f
  (fun i => a[i.val].1,
   ∑ i : Fin b, (a[i.val]).2)

theorem countedVector_value
    (f : Fin b → ZMod 2 × Nat) :
    (countedVector f).1 =
      cache (fun i => (f i).1) := by
  funext i
  simp [countedVector, cache]

theorem countedVector_cost
    (f : Fin b → ZMod 2 × Nat) :
    (countedVector f).2 =
      ∑ i : Fin b, (f i).2 := by
  simp [countedVector]

theorem countedVector_constant
    (f : Fin b → ZMod 2 × Nat)
    (k : Nat)
    (h : ∀ i, (f i).2 = k) :
    (countedVector f).2 = b*k := by
  rw [countedVector_cost]
  simp [h]

/-- Counted materialized coordinate addition. -/
def countedAdd (x y : Bits b) : Bits b × Cost :=
  let a := countedVector
    (fun i => countedBitAdd (x i) (y i))
  (a.1, ⟨a.2, 2*b, b, 0, 0⟩)

theorem countedAdd_value (x y : Bits b) :
    (countedAdd x y).1 = cache (x+y) := by
  unfold countedAdd
  rw [countedVector_value]
  rfl

theorem countedAdd_arithmetic (x y : Bits b) :
    (countedAdd x y).2.arithmetic = b := by
  change (countedVector
    (fun i => countedBitAdd (x i) (y i))).2 = b
  rw [countedVector_constant _ 1 (by intro i; rfl)]
  simp

theorem countedAdd_cost (x y : Bits b) :
    (countedAdd x y).2 =
      ⟨b, 2*b, b, 0, 0⟩ := by
  have h := countedAdd_arithmetic x y
  change (countedVector
    (fun i => countedBitAdd (x i) (y i))).2 = b at h
  change
    (⟨(countedVector
      (fun i => countedBitAdd (x i) (y i))).2,
      2*b, b, 0, 0⟩ : Cost) =
        ⟨b, 2*b, b, 0, 0⟩
  rw [h]

theorem countedAdd_total (x y : Bits b) :
    total (countedAdd x y).2 = 4*b := by
  rw [countedAdd_cost]
  simp [total]
  omega

/--
Counted coordinate computation for the canonical quotient
shift. The formula is identical to Shift.shift.
-/
def countedShiftCoordinate
    (z x : Bits b) (i : Fin b) : ZMod 2 × Nat :=
  let p := countedBitMul (get x (b-1)) (z i)
  let a := countedBitSub
    (if i.val = 0 then 0 else get x (i.val-1))
    p.1
  (a.1, p.2+a.2)

theorem countedShiftCoordinate_value
    (z x : Bits b) (i : Fin b) :
    (countedShiftCoordinate z x i).1 =
      (if i.val = 0 then 0 else get x (i.val-1)) -
        get x (b-1) * z i := by
  rfl

theorem countedShiftCoordinate_cost
    (z x : Bits b) (i : Fin b) :
    (countedShiftCoordinate z x i).2 = 2 := by
  rfl

/--
The access counter is a conservative logical bound:
three coordinate reads, one output write, and up to
three coordinate-level branch decisions per entry.
-/
def countedShift (z x : Bits b) : Bits b × Cost :=
  let a := countedVector (countedShiftCoordinate z x)
  (a.1, ⟨a.2, 3*b, b, 3*b, 0⟩)

theorem countedShift_value (z x : Bits b) :
    (countedShift z x).1 = shift z x := by
  unfold countedShift
  rw [countedVector_value]
  rfl

theorem countedShift_arithmetic (z x : Bits b) :
    (countedShift z x).2.arithmetic = 2*b := by
  change (countedVector
    (countedShiftCoordinate z x)).2 = 2*b
  rw [countedVector_constant _ 2
    (countedShiftCoordinate_cost z x)]
  omega

theorem countedShift_cost (z x : Bits b) :
    (countedShift z x).2 =
      ⟨2*b, 3*b, b, 3*b, 0⟩ := by
  have h := countedShift_arithmetic z x
  change (countedVector
    (countedShiftCoordinate z x)).2 = 2*b at h
  change
    (⟨(countedVector
      (countedShiftCoordinate z x)).2,
      3*b, b, 3*b, 0⟩ : Cost) =
        ⟨2*b, 3*b, b, 3*b, 0⟩
  rw [h]

theorem countedShift_total (z x : Bits b) :
    total (countedShift z x).2 = 9*b := by
  rw [countedShift_cost]
  simp [total]
  omega

/--
Counted recursive multiplication.

This follows the actual canonical recursion:
shift, recursive multiplication of the remaining
coordinates, conditional selection, and cached addition.

The counters are accumulated from the counted
subcomputations rather than assigned at the final result.
-/
def countedMultiply (z : Bits b) :
    (n : Nat) → Bits b → Bits n → Bits b × Cost
  | 0, _, _ => (0, zeroCost)
  | n+1, x, y =>
    let shifted := countedShift z x
    let rest := countedMultiply z n shifted.1
      (fun j => y j.succ)
    let selected := if y 0 = 0 then 0 else x
    let result := countedAdd selected rest.1
    (result.1,
      combine shifted.2
        (combine rest.2
          (combine result.2 ⟨0,1,0,1,1⟩)))

theorem countedMultiply_value
    (z : Bits b) (n : Nat)
    (x : Bits b) (y : Bits n) :
    (countedMultiply z n x y).1 =
      multiply z n x y := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [countedMultiply, countedShift_value,
      countedAdd_value, ih, multiply]

/--
Exact accumulated logical counters under the specified
coordinate-operation accounting model.
-/
theorem countedMultiply_cost
    (z : Bits b) (n : Nat)
    (x : Bits b) (y : Bits n) :
    (countedMultiply z n x y).2 =
      ⟨3*b*n, (5*b+1)*n, 2*b*n,
       (3*b+1)*n, n⟩ := by
  induction n generalizing x with
  | zero =>
    simp [countedMultiply, zeroCost]
  | succ n ih =>
    simp only [countedMultiply, countedShift_cost,
      countedAdd_cost, ih, combine]
    congr 1 <;> ring

theorem countedMultiply_arithmetic
    (z : Bits b) (n : Nat)
    (x : Bits b) (y : Bits n) :
    (countedMultiply z n x y).2.arithmetic =
      3*b*n := by
  rw [countedMultiply_cost]

theorem countedMultiply_stages
    (z : Bits b) (n : Nat)
    (x : Bits b) (y : Bits n) :
    (countedMultiply z n x y).2.stages = n := by
  rw [countedMultiply_cost]

theorem countedMultiply_total
    (z : Bits b) (n : Nat)
    (x : Bits b) (y : Bits n) :
    total (countedMultiply z n x y).2 =
      (13*b+3)*n := by
  rw [countedMultiply_cost]
  unfold total
  ring

def countedMul (z x y : Bits b) : Bits b × Cost :=
  countedMultiply z b x y

theorem countedMul_value (z x y : Bits b) :
    (countedMul z x y).1 = mul z x y := by
  exact countedMultiply_value z b x y

theorem countedMul_arithmetic (z x y : Bits b) :
    (countedMul z x y).2.arithmetic = 3*b^2 := by
  unfold countedMul
  rw [countedMultiply_arithmetic]
  ring

theorem countedMul_total (z x y : Bits b) :
    total (countedMul z x y).2 =
      13*b^2+3*b := by
  unfold countedMul
  rw [countedMultiply_total]
  ring

theorem countedMul_quadratic
    (hb : 1 <= b) (z x y : Bits b) :
    total (countedMul z x y).2 <= 16*b^2 := by
  rw [countedMul_total]
  have h := Nat.mul_le_mul_right b hb
  nlinarith

/-- Algebraic correctness is inherited from canonical multiplication. -/
theorem countedMul_correct
    (hb : 0 < b) (z x y : Bits b) :
    value z (countedMul z x y).1 =
      value z x * value z y := by
  rw [countedMul_value]
  exact value_mul hb z x y

/-- Combined correctness and logical resource theorem. -/
theorem countedMul_correct_cost
    (hb : 0 < b) (z x y : Bits b) :
    value z (countedMul z x y).1 =
      value z x * value z y ∧
    (countedMul z x y).2.arithmetic = 3*b^2 ∧
    total (countedMul z x y).2 <= 16*b^2 := by
  exact ⟨countedMul_correct hb z x y,
    countedMul_arithmetic z x y,
    countedMul_quadratic hb z x y⟩

end ProjectedCensusFV2ShiftCost

#print axioms ProjectedCensusFV2ShiftCost.total_combine
#print axioms ProjectedCensusFV2ShiftCost.total_zero
#print axioms ProjectedCensusFV2ShiftCost.countedCache_value
#print axioms ProjectedCensusFV2ShiftCost.countedCache_cost
#print axioms ProjectedCensusFV2ShiftCost.countedCache_total
#print axioms ProjectedCensusFV2ShiftCost.countedBitAdd_value
#print axioms ProjectedCensusFV2ShiftCost.countedBitAdd_cost
#print axioms ProjectedCensusFV2ShiftCost.countedBitMul_value
#print axioms ProjectedCensusFV2ShiftCost.countedBitMul_cost
#print axioms ProjectedCensusFV2ShiftCost.countedBitSub_value
#print axioms ProjectedCensusFV2ShiftCost.countedBitSub_cost
#print axioms ProjectedCensusFV2ShiftCost.countedVector_value
#print axioms ProjectedCensusFV2ShiftCost.countedVector_cost
#print axioms ProjectedCensusFV2ShiftCost.countedVector_constant
#print axioms ProjectedCensusFV2ShiftCost.countedAdd_value
#print axioms ProjectedCensusFV2ShiftCost.countedAdd_arithmetic
#print axioms ProjectedCensusFV2ShiftCost.countedAdd_cost
#print axioms ProjectedCensusFV2ShiftCost.countedAdd_total
#print axioms ProjectedCensusFV2ShiftCost.countedShiftCoordinate_value
#print axioms ProjectedCensusFV2ShiftCost.countedShiftCoordinate_cost
#print axioms ProjectedCensusFV2ShiftCost.countedShift_value
#print axioms ProjectedCensusFV2ShiftCost.countedShift_arithmetic
#print axioms ProjectedCensusFV2ShiftCost.countedShift_cost
#print axioms ProjectedCensusFV2ShiftCost.countedShift_total
#print axioms ProjectedCensusFV2ShiftCost.countedMultiply_value
#print axioms ProjectedCensusFV2ShiftCost.countedMultiply_cost
#print axioms ProjectedCensusFV2ShiftCost.countedMultiply_arithmetic
#print axioms ProjectedCensusFV2ShiftCost.countedMultiply_stages
#print axioms ProjectedCensusFV2ShiftCost.countedMultiply_total
#print axioms ProjectedCensusFV2ShiftCost.countedMul_value
#print axioms ProjectedCensusFV2ShiftCost.countedMul_arithmetic
#print axioms ProjectedCensusFV2ShiftCost.countedMul_total
#print axioms ProjectedCensusFV2ShiftCost.countedMul_quadratic
#print axioms ProjectedCensusFV2ShiftCost.countedMul_correct
#print axioms ProjectedCensusFV2ShiftCost.countedMul_correct_cost
