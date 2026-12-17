import Research.Combinatorics.ProjectedCensusFV2SearchCost
import Research.Combinatorics.ProjectedCensusFV2Reciprocal
import Research.Combinatorics.ProjectedCensusFV2BinaryCost
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace ProjectedCensusFV2InitialCost

open ProjectedCensusFV2Parameter
open ProjectedCensusFV2Reciprocal
open ProjectedCensusFV2SearchCost
open ProjectedCensusFV2InputCost

variable {F : Type} [Field F] [DecidableEq F]

/-!
Counted reciprocal-element selection.

An Artin comparison charges one field multiplication,
one field addition, and one field equality comparison.

An inversion is charged separately as one abstract
field inversion. These charges are not machine bit time.
-/

def countedArtin (x : F) : F × Nat :=
  let square := x*x
  (square+x, 2)

theorem countedArtin_value (x : F) :
    (countedArtin x).1 = artin x := by
  simp [countedArtin, artin, pow_two]

theorem countedArtin_cost (x : F) :
    (countedArtin x).2 = 2 := by
  rfl

def countedOutsideComparison (a x : F) : Bool × Nat :=
  let t := countedArtin x
  (decide (t.1 ≠ a), t.2+1)

theorem countedOutsideComparison_value (a x : F) :
    (countedOutsideComparison a x).1 =
      decide (artin x ≠ a) := by
  simp [countedOutsideComparison, countedArtin_value]

theorem countedOutsideComparison_cost (a x : F) :
    (countedOutsideComparison a x).2 = 3 := by
  rfl

def countedOutside (a : F) (xs : List F) :
    Bool × Nat :=
  countedAll (countedOutsideComparison a) xs

theorem outsideTest_all (a : F) (xs : List F) :
    outsideTest a xs =
      xs.all (fun x => decide (artin x ≠ a)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [outsideTest, List.all, ih]

theorem countedOutside_value (a : F) (xs : List F) :
    (countedOutside a xs).1 = outsideTest a xs := by
  unfold countedOutside
  rw [countedAll_value, outsideTest_all]
  simp only [countedOutsideComparison_value]

theorem countedOutside_bound (a : F) (xs : List F) :
    (countedOutside a xs).2 ≤ 3*xs.length := by
  unfold countedOutside
  have h := countedAll_bound
    (countedOutsideComparison a) xs 3
    (fun x => by rw [countedOutsideComparison_cost])
  simpa only [Nat.mul_comm] using h

/--
The reciprocal test evaluates the inverse only if
the first outside test succeeds.
-/
def countedReciprocalTest (xs : List F) (a : F) :
    Bool × Nat :=
  let first := countedOutside a xs
  if first.1 then
    let inverse := a⁻¹
    let second := countedOutside inverse xs
    (second.1, first.2+1+second.2)
  else
    (false, first.2)

theorem countedReciprocalTest_value
    (xs : List F) (a : F) :
    (countedReciprocalTest xs a).1 =
      (outsideTest a xs && outsideTest a⁻¹ xs) := by
  cases h : outsideTest a xs <;>
    simp [countedReciprocalTest, countedOutside_value, h]

theorem countedReciprocalTest_bound
    (xs : List F) (a : F) :
    (countedReciprocalTest xs a).2 ≤
      6*xs.length+1 := by
  have h1 := countedOutside_bound a xs
  have h2 := countedOutside_bound a⁻¹ xs
  cases h : outsideTest a xs <;>
    simp only [countedReciprocalTest,
      countedOutside_value, h, Bool.false_eq_true,
      ite_false, ite_true]
  all_goals omega

theorem firstGood_find {A : Type}
    (p : A → Bool) (xs : List A) :
    firstGood p xs = xs.find? p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;>
      simp [firstGood, List.find?, h, ih]

def countedInitialSearch (xs : List F) :
    Option F × Nat :=
  countedFind (countedReciprocalTest xs) xs

theorem countedInitialSearch_value (xs : List F) :
    (countedInitialSearch xs).1 =
      firstGood
        (fun a => outsideTest a xs &&
          outsideTest a⁻¹ xs) xs := by
  unfold countedInitialSearch
  rw [countedFind_value, firstGood_find]
  simp only [countedReciprocalTest_value]

theorem countedInitialSearch_bound (xs : List F) :
    (countedInitialSearch xs).2 ≤
      xs.length*(6*xs.length+1) := by
  unfold countedInitialSearch
  exact countedFind_bound
    (countedReciprocalTest xs)
    xs
    (6*xs.length+1)
    (countedReciprocalTest_bound xs)

def countedInitial (xs : List F) : F × Nat :=
  let result := countedInitialSearch xs
  (result.1.getD 0, result.2)

theorem countedInitial_value (xs : List F) :
    (countedInitial xs).1 = initial xs := by
  change (countedInitialSearch xs).1.getD 0 =
    (firstGood
      (fun a => outsideTest a xs &&
        outsideTest a⁻¹ xs) xs).getD 0
  rw [countedInitialSearch_value]

theorem countedInitial_bound (xs : List F) :
    (countedInitial xs).2 ≤
      xs.length*(6*xs.length+1) := by
  exact countedInitialSearch_bound xs

theorem countedInitial_correct
    [Finite F]
    (two : (1 : F)+1 = 0)
    (xs : List F)
    (full : ∀ x : F, x ∈ xs) :
    Outside (countedInitial xs).1 ∧
      Outside ((countedInitial xs).1)⁻¹ := by
  rw [countedInitial_value]
  exact initial_spec two xs full

theorem countedInitial_correct_cost
    [Finite F]
    (two : (1 : F)+1 = 0)
    (xs : List F)
    (full : ∀ x : F, x ∈ xs) :
    Outside (countedInitial xs).1 ∧
      Outside ((countedInitial xs).1)⁻¹ ∧
      (countedInitial xs).2 ≤
        xs.length*(6*xs.length+1) := by
  obtain ⟨h1,h2⟩ := countedInitial_correct two xs full
  exact ⟨h1,h2,countedInitial_bound xs⟩

theorem countedInitial_cardinality_bound
    [Fintype F]
    (xs : List F)
    (full : ∀ x : F, x ∈ xs)
    (nd : xs.Nodup) :
    (countedInitial xs).2 ≤
      Fintype.card F*(6*Fintype.card F+1) := by
  have hset : xs.toFinset = Finset.univ := by
    ext x
    simp [full x]
  have hlen : xs.length = Fintype.card F := by
    calc
      xs.length = xs.toFinset.card :=
        (List.toFinset_card_of_nodup nd).symm
      _ = Fintype.card F := by rw [hset, Finset.card_univ]
  simpa only [hlen] using countedInitial_bound xs

end ProjectedCensusFV2InitialCost


namespace ProjectedCensusFV2SelectionTransfer

open ProjectedCensusFV2SearchCost
open ProjectedCensusFV2InitialCost
open ProjectedCensusFV2InputCost

def originalSize (s : List Bool) : Nat :=
  4*inputLength s+1

def cardinalityBudget (s : List Bool) : Nat :=
  64*(originalSize s)^2

theorem cardinalityBudget_positive (s : List Bool) :
    0 < cardinalityBudget s := by
  unfold cardinalityBudget originalSize
  positivity

theorem cardinalityBudget_correct (s : List Bool) :
    2^(baseWidth s) ≤ cardinalityBudget s := by
  exact baseCardinality_input_bound s

theorem modulusSearch_input_bound (s : List Bool) :
    (countedSelect (baseWidth s)).2 ≤
      262144*(originalSize s)^6*
        (2*baseWidth s+1)^2 := by
  have hq := cardinalityBudget_correct s
  have h3 :
      (2^(baseWidth s))^3 ≤
        (cardinalityBudget s)^3 :=
    Nat.pow_le_pow_left hq 3
  calc
    _ ≤ (2^(baseWidth s))^3 *
          pairBudget (baseWidth s) :=
      countedSelect_bound (baseWidth s)
    _ ≤ (cardinalityBudget s)^3 *
          pairBudget (baseWidth s) :=
      Nat.mul_le_mul_right _ h3
    _ = _ := by
      unfold cardinalityBudget pairBudget
      ring

theorem initialSelection_input_bound
    {F : Type} [Field F] [DecidableEq F]
    (s : List Bool) (xs : List F)
    (hlen : xs.length = 2^(baseWidth s)) :
    (countedInitial xs).2 ≤
      cardinalityBudget s*(6*cardinalityBudget s+1) := by
  have hq := cardinalityBudget_correct s
  have hl : xs.length ≤ cardinalityBudget s := by
    rw [hlen]
    exact hq
  have hr : 6*xs.length+1 ≤
      6*cardinalityBudget s+1 := by omega
  exact le_trans (countedInitial_bound xs)
    (Nat.mul_le_mul hl hr)

theorem initialSelection_polynomial_bound
    {F : Type} [Field F] [DecidableEq F]
    (s : List Bool) (xs : List F)
    (hlen : xs.length = 2^(baseWidth s)) :
    (countedInitial xs).2 ≤
      24576*(originalSize s)^4+
      64*(originalSize s)^2 := by
  calc
    _ ≤ cardinalityBudget s*
          (6*cardinalityBudget s+1) :=
      initialSelection_input_bound s xs hlen
    _ = _ := by
      unfold cardinalityBudget
      ring

/--
Conservative repeated-enumeration entry budget.

One outer enumeration, at most q second-level
enumerations, and at most q^2 third-level enumerations.

This is a separate budget, not a measured runtime
or a proof about compiler sharing.
-/
def enumerationBudget (b : Nat) : Nat :=
  (1+2^b+(2^b)^2)*(countedVectors b).2

theorem enumerationBudget_bound (b : Nat) :
    enumerationBudget b ≤
      2*2^b*(1+2^b+(2^b)^2) := by
  unfold enumerationBudget
  calc
    _ ≤ (1+2^b+(2^b)^2)*(2*2^b) :=
      Nat.mul_le_mul_left _ (countedVectors_bound b)
    _ = _ := by ring

theorem enumerationBudget_input_bound (s : List Bool) :
    enumerationBudget (baseWidth s) ≤
      2*cardinalityBudget s*
        (1+cardinalityBudget s+(cardinalityBudget s)^2) := by
  have hq := cardinalityBudget_correct s
  have h2 :
      (2^(baseWidth s))^2 ≤
        (cardinalityBudget s)^2 :=
    Nat.pow_le_pow_left hq 2
  have hleft :
      2*2^(baseWidth s) ≤
        2*cardinalityBudget s := by omega
  have hright :
      1+2^(baseWidth s)+(2^(baseWidth s))^2 ≤
        1+cardinalityBudget s+(cardinalityBudget s)^2 := by
    omega
  exact le_trans (enumerationBudget_bound (baseWidth s))
    (Nat.mul_le_mul hleft hright)

/--
Combined heterogeneous logical accounting.

The components are convolution terms, abstract field
operations/comparisons, and enumeration entries.
Their sum is not an operational bit-time measure.
-/
def combinedSelectionCounter
    {F : Type} [Field F] [DecidableEq F]
    (s : List Bool) (xs : List F) : Nat :=
  (countedSelect (baseWidth s)).2 +
  (countedInitial xs).2 +
  enumerationBudget (baseWidth s)

def combinedSelectionBudget (s : List Bool) : Nat :=
  262144*(originalSize s)^6*(2*baseWidth s+1)^2 +
  24576*(originalSize s)^4 +
  64*(originalSize s)^2 +
  2*cardinalityBudget s*
    (1+cardinalityBudget s+(cardinalityBudget s)^2)

theorem combinedSelection_bound
    {F : Type} [Field F] [DecidableEq F]
    (s : List Bool) (xs : List F)
    (hlen : xs.length = 2^(baseWidth s)) :
    combinedSelectionCounter s xs ≤
      combinedSelectionBudget s := by
  have hm := modulusSearch_input_bound s
  have hi := initialSelection_polynomial_bound s xs hlen
  have he := enumerationBudget_input_bound s
  unfold combinedSelectionCounter combinedSelectionBudget
  omega

end ProjectedCensusFV2SelectionTransfer

#print axioms ProjectedCensusFV2InitialCost.countedArtin_value
#print axioms ProjectedCensusFV2InitialCost.countedArtin_cost
#print axioms ProjectedCensusFV2InitialCost.countedOutsideComparison_value
#print axioms ProjectedCensusFV2InitialCost.countedOutsideComparison_cost
#print axioms ProjectedCensusFV2InitialCost.outsideTest_all
#print axioms ProjectedCensusFV2InitialCost.countedOutside_value
#print axioms ProjectedCensusFV2InitialCost.countedOutside_bound
#print axioms ProjectedCensusFV2InitialCost.countedReciprocalTest_value
#print axioms ProjectedCensusFV2InitialCost.countedReciprocalTest_bound
#print axioms ProjectedCensusFV2InitialCost.firstGood_find
#print axioms ProjectedCensusFV2InitialCost.countedInitialSearch_value
#print axioms ProjectedCensusFV2InitialCost.countedInitialSearch_bound
#print axioms ProjectedCensusFV2InitialCost.countedInitial_value
#print axioms ProjectedCensusFV2InitialCost.countedInitial_bound
#print axioms ProjectedCensusFV2InitialCost.countedInitial_correct
#print axioms ProjectedCensusFV2InitialCost.countedInitial_correct_cost
#print axioms ProjectedCensusFV2InitialCost.countedInitial_cardinality_bound
#print axioms ProjectedCensusFV2SelectionTransfer.cardinalityBudget_positive
#print axioms ProjectedCensusFV2SelectionTransfer.cardinalityBudget_correct
#print axioms ProjectedCensusFV2SelectionTransfer.modulusSearch_input_bound
#print axioms ProjectedCensusFV2SelectionTransfer.initialSelection_input_bound
#print axioms ProjectedCensusFV2SelectionTransfer.initialSelection_polynomial_bound
#print axioms ProjectedCensusFV2SelectionTransfer.enumerationBudget_bound
#print axioms ProjectedCensusFV2SelectionTransfer.enumerationBudget_input_bound
#print axioms ProjectedCensusFV2SelectionTransfer.combinedSelection_bound
