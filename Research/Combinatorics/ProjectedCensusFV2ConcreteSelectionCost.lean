import Research.Combinatorics.ProjectedCensusFV2InitialCost
import Research.Combinatorics.ProjectedCensusFV2ShiftCost
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace ProjectedCensusFV2ConcreteSelectionCost

open Polynomial
open ProjectedCensusFV2Search
open ProjectedCensusFV2SearchCost
open ProjectedCensusFV2Shift
open ProjectedCensusFV2ShiftCost

variable {b : Nat}

/-!
Concrete selection accounting.

The counters track binary arithmetic and explicitly
assigned coordinate-comparison and enumeration charges.

They do not account for machine allocation, address
arithmetic, closure evaluation, or physical storage.
-/

theorem binaryEnumeration_complete (x : Bits b) :
    x ∈ (countedVectors b).1 := by
  rw [countedVectors_value]
  exact vectors_full x

theorem binaryEnumeration_exact (b : Nat) :
    (countedVectors b).1.length = 2^b ∧
      (countedVectors b).2+1 = 2*2^b := by
  exact ⟨countedVectors_length b,
    countedVectors_cost b⟩

/-- Coordinatewise equality with short-circuit accounting. -/
def countedEqual (x y : Bits b) : Bool × Nat :=
  countedAll
    (fun i : Fin b => (decide (x i = y i), 1))
    (List.finRange b)

theorem countedEqual_value (x y : Bits b) :
    (countedEqual x y).1 = decide (x = y) := by
  unfold countedEqual
  rw [countedAll_value]
  by_cases h : x = y
  · subst y
    simp
  · have hn : ¬ ∀ i : Fin b, x i = y i := by
      intro e
      exact h (funext e)
    have he : ∃ i : Fin b, x i ≠ y i := by
      by_contra hnone
      apply hn
      intro i
      by_contra hi
      exact hnone ⟨i, hi⟩
    simpa [h] using he

theorem countedEqual_bound (x y : Bits b) :
    (countedEqual x y).2 ≤ b := by
  unfold countedEqual
  have h := countedAll_bound
    (fun i : Fin b => (decide (x i = y i), 1))
    (List.finRange b) 1 (fun _ => le_rfl)
  simpa using h

/-- One concrete candidate-inverse test. -/
def countedInverseTest (z x y : Bits b) :
    Bool × Nat :=
  let product := countedMul z x y
  let comparison := countedEqual product.1 (unit b)
  (comparison.1, total product.2 + comparison.2)

theorem countedInverseTest_value (z x y : Bits b) :
    (countedInverseTest z x y).1 =
      decide (mul z x y = unit b) := by
  simp only [countedInverseTest,
    countedEqual_value, countedMul_value]

def inverseTestBudget (b : Nat) : Nat :=
  16*b^2+b

theorem countedInverseTest_bound
    (hb : 0 < b) (z x y : Bits b) :
    (countedInverseTest z x y).2 ≤
      inverseTestBudget b := by
  have hm := countedMul_quadratic hb z x y
  have he := countedEqual_bound
    (countedMul z x y).1 (unit b)
  change
    total (countedMul z x y).2 +
      (countedEqual (countedMul z x y).1 (unit b)).2 ≤
        16*b^2+b
  exact Nat.add_le_add hm he

/--
Enumerate the binary field once and accumulate the
cost of each attempted inverse candidate.
-/
def countedInverse (z x : Bits b) : Bits b × Nat :=
  let entries := countedVectors b
  let result :=
    countedFind (countedInverseTest z x) entries.1
  (result.1.getD 0, entries.2+result.2)

theorem countedInverse_value (z x : Bits b) :
    (countedInverse z x).1 = inverse z x := by
  change
    (countedFind (countedInverseTest z x)
      (countedVectors b).1).1.getD 0 =
      ((vectors b).find?
        (fun y => decide (mul z x y = unit b))).getD 0
  rw [countedFind_value, countedVectors_value]
  simp only [countedInverseTest_value]

def inverseBudget (b : Nat) : Nat :=
  2^b*(inverseTestBudget b+2)

theorem countedInverse_bound
    (hb : 0 < b) (z x : Bits b) :
    (countedInverse z x).2 ≤ inverseBudget b := by
  have he := countedVectors_bound b
  have hs := countedFind_bound
    (countedInverseTest z x)
    (countedVectors b).1
    (inverseTestBudget b)
    (countedInverseTest_bound hb z x)
  rw [countedVectors_length] at hs
  unfold countedInverse inverseBudget
  calc
    _ ≤ 2*2^b+2^b*inverseTestBudget b :=
      Nat.add_le_add he hs
    _ = _ := by ring

theorem countedInverse_zero
    (hb : 0 < b) (z : Bits b) :
    (countedInverse z 0).1 = 0 := by
  rw [countedInverse_value]
  exact inv_zero hb z

theorem countedInverse_correct
    (hb : 0 < b) (z : Bits b)
    (irr : Irreducible (candidate z))
    (x : Bits b) (hx : x ≠ 0) :
    mul z x (countedInverse z x).1 = unit b := by
  rw [countedInverse_value]
  exact inverse_spec hb z irr x hx

theorem countedInverse_correct_cost
    (hb : 0 < b) (z : Bits b)
    (irr : Irreducible (candidate z))
    (x : Bits b) (hx : x ≠ 0) :
    mul z x (countedInverse z x).1 = unit b ∧
      (countedInverse z x).2 ≤ inverseBudget b := by
  exact ⟨countedInverse_correct hb z irr x hx,
    countedInverse_bound hb z x⟩

/-!
Repeated enumeration is now part of each nested
search evaluator rather than an external budget.
-/

def fullSecondFactors (z x : Bits b) :
    Bool × Nat :=
  let entries := countedVectors b
  let result := countedAll
    (fun y =>
      let a := countedMatchesProduct z x y
      (!a.1, a.2))
    entries.1
  (result.1, entries.2+result.2)

theorem fullSecondFactors_value (z x : Bits b) :
    (fullSecondFactors z x).1 =
      (countedSecondFactors z x).1 := by
  simp only [fullSecondFactors,
    countedSecondFactors, countedVectors_value]

def secondBudget (b : Nat) : Nat :=
  2*2^b+2^b*pairBudget b

theorem fullSecondFactors_bound (z x : Bits b) :
    (fullSecondFactors z x).2 ≤ secondBudget b := by
  have he := countedVectors_bound b
  have ha := countedAll_bound
    (fun y : Bits b =>
      let a := countedMatchesProduct z x y
      (!a.1, a.2))
    (countedVectors b).1
    (pairBudget b)
    (fun y => countedMatchesProduct_bound z x y)
  rw [countedVectors_length] at ha
  unfold fullSecondFactors secondBudget
  exact Nat.add_le_add he ha

def fullTest (z : Bits b) : Bool × Nat :=
  let entries := countedVectors b
  let result :=
    countedAll (fullSecondFactors z) entries.1
  (result.1, entries.2+result.2)

theorem fullTest_value (z : Bits b) :
    (fullTest z).1 = (countedTest z).1 := by
  unfold fullTest countedTest
  simp only [countedAll_value,
    countedVectors_value, fullSecondFactors_value]

def testBudget (b : Nat) : Nat :=
  2*2^b+2^b*secondBudget b

theorem fullTest_bound (z : Bits b) :
    (fullTest z).2 ≤ testBudget b := by
  have he := countedVectors_bound b
  have ht := countedAll_bound
    (fullSecondFactors z)
    (countedVectors b).1
    (secondBudget b)
    (fullSecondFactors_bound z)
  rw [countedVectors_length] at ht
  unfold fullTest testBudget
  exact Nat.add_le_add he ht

def fullSearch (b : Nat) : Option (Bits b) × Nat :=
  let entries := countedVectors b
  let result := countedFind fullTest entries.1
  (result.1, entries.2+result.2)

theorem fullSearch_value (b : Nat) :
    (fullSearch b).1 = search b := by
  rw [← countedSearch_value]
  unfold fullSearch countedSearch
  simp only [countedFind_value,
    countedVectors_value, fullTest_value]

def fullSearchBudget (b : Nat) : Nat :=
  2*2^b+2^b*testBudget b

theorem fullSearch_bound (b : Nat) :
    (fullSearch b).2 ≤ fullSearchBudget b := by
  have he := countedVectors_bound b
  have hs := countedFind_bound
    fullTest
    (countedVectors b).1
    (testBudget b)
    (fun z => fullTest_bound z)
  rw [countedVectors_length] at hs
  unfold fullSearch fullSearchBudget
  exact Nat.add_le_add he hs

theorem fullSearchBudget_expanded (b : Nat) :
    fullSearchBudget b =
      (2^b)^3*pairBudget b+
        2*2^b*(1+2^b+(2^b)^2) := by
  unfold fullSearchBudget testBudget secondBudget
  ring

def fullSelect (b : Nat) : Bits b × Nat :=
  let result := fullSearch b
  (result.1.getD 0, result.2)

theorem fullSelect_value (b : Nat) :
    (fullSelect b).1 = select b := by
  change (fullSearch b).1.getD 0 =
    (search b).getD 0
  rw [fullSearch_value]

theorem fullSelect_bound (b : Nat) :
    (fullSelect b).2 ≤
      (2^b)^3*pairBudget b+
        2*2^b*(1+2^b+(2^b)^2) := by
  rw [← fullSearchBudget_expanded]
  exact fullSearch_bound b

theorem fullSelect_correct_cost (hb : 0 < b) :
    (candidate (fullSelect b).1).Monic ∧
      Irreducible (candidate (fullSelect b).1) ∧
      (candidate (fullSelect b).1).natDegree = b ∧
      (fullSelect b).2 ≤ fullSearchBudget b := by
  have h := selected hb
  rw [← fullSelect_value] at h
  exact ⟨h.1, h.2.1, h.2.2, fullSearch_bound b⟩

end ProjectedCensusFV2ConcreteSelectionCost


namespace ProjectedCensusFV2ConcreteTransfer

open ProjectedCensusFV2InputCost
open ProjectedCensusFV2SelectionTransfer
open ProjectedCensusFV2ConcreteSelectionCost
open ProjectedCensusFV2Search
open ProjectedCensusFV2SearchCost

/-- A deliberately coarse elementary width bound. -/
theorem nat_le_binaryPower (n : Nat) :
    n ≤ 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    have hp : 0 < 2^n := by positivity
    omega

theorem baseWidth_linear (s : List Bool) :
    baseWidth s ≤ 8*originalSize s := by
  have hr := nat_le_binaryPower (towerDepth s)
  have hd := extensionDegree_upper s
  rw [budget_exact] at hd
  rw [width_exact]
  unfold extensionDegree at hd
  unfold originalSize
  omega

theorem baseWidth_positive (s : List Bool) :
    0 < baseWidth s := by
  rw [width_exact]
  omega

theorem originalSize_positive (s : List Bool) :
    0 < originalSize s := by
  unfold originalSize
  omega

theorem pairBudget_input_bound (s : List Bool) :
    pairBudget (baseWidth s) ≤
      289*(originalSize s)^2 := by
  have hw := baseWidth_linear s
  have hp := originalSize_positive s
  have h :
      2*baseWidth s+1 ≤ 17*originalSize s := by
    omega
  unfold pairBudget
  calc
    _ ≤ (17*originalSize s)^2 :=
      Nat.pow_le_pow_left h 2
    _ = _ := by ring

theorem inverseTestBudget_input_bound (s : List Bool) :
    inverseTestBudget (baseWidth s)+2 ≤
      1034*(originalSize s)^2 := by
  have hw := baseWidth_linear s
  have hp := originalSize_positive s
  have h2 := Nat.mul_le_mul hw hw
  have hm : originalSize s ≤ (originalSize s)^2 := by
    nlinarith
  unfold inverseTestBudget
  nlinarith

theorem inverse_input_bound
    (s : List Bool)
    (z x : Bits (baseWidth s)) :
    (countedInverse z x).2 ≤
      66176*(originalSize s)^4 := by
  have hq := cardinalityBudget_correct s
  have ht := inverseTestBudget_input_bound s
  calc
    _ ≤ inverseBudget (baseWidth s) :=
      countedInverse_bound (baseWidth_positive s) z x
    _ ≤ cardinalityBudget s*
          (1034*(originalSize s)^2) :=
      Nat.mul_le_mul hq ht
    _ = _ := by
      unfold cardinalityBudget
      ring

theorem fullSelect_input_bound (s : List Bool) :
    (fullSelect (baseWidth s)).2 ≤
      75759616*(originalSize s)^8+
        2*cardinalityBudget s*
          (1+cardinalityBudget s+(cardinalityBudget s)^2) := by
  have hq := cardinalityBudget_correct s
  have hp := pairBudget_input_bound s
  have hq2 := Nat.pow_le_pow_left hq 2
  have hq3 := Nat.pow_le_pow_left hq 3
  have hprod := Nat.mul_le_mul hq3 hp
  have hleft :
      2*2^(baseWidth s) ≤
        2*cardinalityBudget s := by omega
  have hright :
      1+2^(baseWidth s)+(2^(baseWidth s))^2 ≤
        1+cardinalityBudget s+(cardinalityBudget s)^2 := by
    omega
  have he := Nat.mul_le_mul hleft hright
  calc
    _ ≤ (2^(baseWidth s))^3*
          pairBudget (baseWidth s)+
          2*2^(baseWidth s)*
            (1+2^(baseWidth s)+(2^(baseWidth s))^2) :=
      fullSelect_bound (baseWidth s)
    _ ≤ (cardinalityBudget s)^3*
          (289*(originalSize s)^2)+
          2*cardinalityBudget s*
            (1+cardinalityBudget s+(cardinalityBudget s)^2) :=
      Nat.add_le_add hprod he
    _ = _ := by
      unfold cardinalityBudget
      ring

end ProjectedCensusFV2ConcreteTransfer

#print axioms ProjectedCensusFV2ConcreteSelectionCost.binaryEnumeration_complete
#print axioms ProjectedCensusFV2ConcreteSelectionCost.binaryEnumeration_exact
#print axioms ProjectedCensusFV2ConcreteSelectionCost.countedEqual_value
#print axioms ProjectedCensusFV2ConcreteSelectionCost.countedEqual_bound
#print axioms ProjectedCensusFV2ConcreteSelectionCost.countedInverseTest_value
#print axioms ProjectedCensusFV2ConcreteSelectionCost.countedInverseTest_bound
#print axioms ProjectedCensusFV2ConcreteSelectionCost.countedInverse_value
#print axioms ProjectedCensusFV2ConcreteSelectionCost.countedInverse_bound
#print axioms ProjectedCensusFV2ConcreteSelectionCost.countedInverse_zero
#print axioms ProjectedCensusFV2ConcreteSelectionCost.countedInverse_correct
#print axioms ProjectedCensusFV2ConcreteSelectionCost.countedInverse_correct_cost
#print axioms ProjectedCensusFV2ConcreteSelectionCost.fullSecondFactors_value
#print axioms ProjectedCensusFV2ConcreteSelectionCost.fullSecondFactors_bound
#print axioms ProjectedCensusFV2ConcreteSelectionCost.fullTest_value
#print axioms ProjectedCensusFV2ConcreteSelectionCost.fullTest_bound
#print axioms ProjectedCensusFV2ConcreteSelectionCost.fullSearch_value
#print axioms ProjectedCensusFV2ConcreteSelectionCost.fullSearch_bound
#print axioms ProjectedCensusFV2ConcreteSelectionCost.fullSearchBudget_expanded
#print axioms ProjectedCensusFV2ConcreteSelectionCost.fullSelect_value
#print axioms ProjectedCensusFV2ConcreteSelectionCost.fullSelect_bound
#print axioms ProjectedCensusFV2ConcreteSelectionCost.fullSelect_correct_cost
#print axioms ProjectedCensusFV2ConcreteTransfer.nat_le_binaryPower
#print axioms ProjectedCensusFV2ConcreteTransfer.baseWidth_linear
#print axioms ProjectedCensusFV2ConcreteTransfer.baseWidth_positive
#print axioms ProjectedCensusFV2ConcreteTransfer.originalSize_positive
#print axioms ProjectedCensusFV2ConcreteTransfer.pairBudget_input_bound
#print axioms ProjectedCensusFV2ConcreteTransfer.inverseTestBudget_input_bound
#print axioms ProjectedCensusFV2ConcreteTransfer.inverse_input_bound
#print axioms ProjectedCensusFV2ConcreteTransfer.fullSelect_input_bound
