import Research.Combinatorics.ProjectedCensusFV2Search
import Research.Combinatorics.ProjectedCensusFV2ShiftCost
import Research.Combinatorics.ProjectedCensusFV2BinaryCost
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace ProjectedCensusFV2SearchCost

open ProjectedCensusFV2Search
open ProjectedCensusFV2ShiftCost
open Polynomial

variable {b : Nat}

/-!
The search evaluator counts actual predicate evaluations
and convolution terms.

List traversal, coordinate-function evaluation, allocation,
and machine indexing require separate operational bounds.
-/

/-- Counted short-circuit universal list predicate. -/
def countedAll {A : Type}
    (p : A → Bool × Nat) :
    List A → Bool × Nat
  | [] => (true, 0)
  | x :: xs =>
    let a := p x
    if a.1 then
      let rest := countedAll p xs
      (rest.1, a.2 + rest.2)
    else
      (false, a.2)

theorem countedAll_value {A : Type}
    (p : A → Bool × Nat) (xs : List A) :
    (countedAll p xs).1 =
      xs.all (fun x => (p x).1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : (p x).1 <;>
      simp [countedAll, List.all, h, ih]

theorem countedAll_bound {A : Type}
    (p : A → Bool × Nat) (xs : List A)
    (K : Nat)
    (h : ∀ x, (p x).2 ≤ K) :
    (countedAll p xs).2 ≤ xs.length * K := by
  induction xs with
  | nil =>
    simp [countedAll]
  | cons x xs ih =>
    have hx := h x
    cases e : (p x).1 <;>
      simp only [countedAll, e, Bool.false_eq_true,
        ite_false, ite_true, List.length_cons]
    all_goals
      rw [Nat.add_mul]
      omega

/-- Counted short-circuit first successful candidate. -/
def countedFind {A : Type}
    (p : A → Bool × Nat) :
    List A → Option A × Nat
  | [] => (none, 0)
  | x :: xs =>
    let a := p x
    if a.1 then
      (some x, a.2)
    else
      let rest := countedFind p xs
      (rest.1, a.2 + rest.2)

theorem countedFind_value {A : Type}
    (p : A → Bool × Nat) (xs : List A) :
    (countedFind p xs).1 =
      xs.find? (fun x => (p x).1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : (p x).1 <;>
      simp [countedFind, List.find?, h, ih]

theorem countedFind_bound {A : Type}
    (p : A → Bool × Nat) (xs : List A)
    (K : Nat)
    (h : ∀ x, (p x).2 ≤ K) :
    (countedFind p xs).2 ≤ xs.length * K := by
  induction xs with
  | nil =>
    simp [countedFind]
  | cons x xs ih =>
    have hx := h x
    cases e : (p x).1 <;>
      simp only [countedFind, e, Bool.false_eq_true,
        ite_false, ite_true, List.length_cons]
    all_goals
      rw [Nat.add_mul]
      omega

/--
Counted binary enumeration.

The counter measures generated candidate-list entries,
including the entries created at preceding recursion levels.
It does not measure their physical representation size.
-/
def countedVectors :
    (n : Nat) → List (Bits n) × Nat
  | 0 => ([Fin.elim0], 1)
  | n+1 =>
    let a := countedVectors n
    let left := a.1.map (Fin.cons 0)
    let right := a.1.map (Fin.cons 1)
    (left ++ right,
      a.2 + left.length + right.length)

theorem countedVectors_value (n : Nat) :
    (countedVectors n).1 = vectors n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [countedVectors, vectors, ih]

theorem countedVectors_length (n : Nat) :
    (countedVectors n).1.length = 2^n := by
  rw [countedVectors_value, vectors_length]

theorem countedVectors_cost (n : Nat) :
    (countedVectors n).2 + 1 = 2 * 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [countedVectors, List.length_map,
      countedVectors_length, pow_succ]
    omega

theorem countedVectors_bound (n : Nat) :
    (countedVectors n).2 ≤ 2 * 2^n := by
  have h := countedVectors_cost n
  omega

/--
Counted convolution terms.

The value and counter are computed over the same
antidiagonal used by the canonical convolution.
-/
def countedConvolution
    (x y : Bits b) (i : Nat) : ZMod 2 × Nat :=
  let terms := Finset.antidiagonal i
  let product := fun p : Nat × Nat =>
    countedBitMul (get x p.1) (get y p.2)
  (∑ p ∈ terms, (product p).1,
   ∑ p ∈ terms, (product p).2)

theorem countedConvolution_value
    (x y : Bits b) (i : Nat) :
    (countedConvolution x y i).1 =
      convolution x y i := by
  rfl

theorem countedConvolution_cost
    (x y : Bits b) (i : Nat) :
    (countedConvolution x y i).2 = i+1 := by
  simp only [countedConvolution, countedBitMul,
    Finset.sum_const, nsmul_eq_mul, Nat.mul_one]
  first
  | exact Nat.card_antidiagonal i
  | exact Finset.Nat.card_antidiagonal i
  | simp
  | exact?
  | omega

/--
One coefficient comparison.

The counter measures the convolution multiplication
terms, not the additional comparison and addition.
-/
def countedCoefficient
    (z x y : Bits b) (i : Nat) : Bool × Nat :=
  let a := countedConvolution x y i
  (decide ((if i = b then 1 else 0) +
    get z i = a.1), a.2)

theorem countedCoefficient_value
    (z x y : Bits b) (i : Nat) :
    (countedCoefficient z x y i).1 =
      decide ((if i = b then 1 else 0) +
        get z i = convolution x y i) := by
  rfl

theorem countedCoefficient_cost
    (z x y : Bits b) (i : Nat) :
    (countedCoefficient z x y i).2 = i+1 := by
  exact countedConvolution_cost x y i

/--
Counted universal predicate with a local bound
that is required only on the supplied list.
-/
theorem countedAll_local_bound {A : Type}
    (p : A → Bool × Nat) (xs : List A)
    (K : Nat)
    (h : ∀ x ∈ xs, (p x).2 ≤ K) :
    (countedAll p xs).2 ≤ xs.length * K := by
  induction xs with
  | nil =>
    simp [countedAll]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : ∀ y ∈ xs, (p y).2 ≤ K := by
      intro y hy
      exact h y (by simp [hy])
    have hr := ih ht
    cases e : (p x).1 <;>
      simp only [countedAll, e, Bool.false_eq_true,
        ite_false, ite_true, List.length_cons]
    all_goals
      rw [Nat.add_mul]
      omega

/-- Counted canonical product matching. -/
def countedMatchesProduct
    (z x y : Bits b) : Bool × Nat :=
  countedAll (countedCoefficient z x y)
    (List.range (2*b+1))

theorem countedMatchesProduct_value
    (z x y : Bits b) :
    (countedMatchesProduct z x y).1 =
      matchesProduct z x y := by
  unfold countedMatchesProduct matchesProduct
  rw [countedAll_value]
  rfl

/--
Conservative uniform bound for a product test.

Each of at most 2*b+1 coefficient comparisons
contains at most 2*b+1 convolution terms.
-/
def pairBudget (b : Nat) : Nat :=
  (2*b+1)^2

theorem countedMatchesProduct_bound
    (z x y : Bits b) :
    (countedMatchesProduct z x y).2 ≤
      pairBudget b := by
  unfold countedMatchesProduct pairBudget
  have h := countedAll_local_bound
    (countedCoefficient z x y)
    (List.range (2*b+1))
    (2*b+1)
    (by
      intro i hi
      rw [countedCoefficient_cost]
      have hm := List.mem_range.mp hi
      omega)
  simpa only [List.length_range, pow_two] using h

/-- Counted rejection of all second factors. -/
def countedSecondFactors
    (z x : Bits b) : Bool × Nat :=
  countedAll
    (fun y =>
      let a := countedMatchesProduct z x y
      (!a.1, a.2))
    (vectors b)

theorem countedSecondFactors_value
    (z x : Bits b) :
    (countedSecondFactors z x).1 =
      (vectors b).all
        (fun y => !(matchesProduct z x y)) := by
  unfold countedSecondFactors
  rw [countedAll_value]
  simp only [countedMatchesProduct_value]

theorem countedSecondFactors_bound
    (z x : Bits b) :
    (countedSecondFactors z x).2 ≤
      2^b * pairBudget b := by
  unfold countedSecondFactors
  have h := countedAll_bound
    (fun y =>
      let a := countedMatchesProduct z x y
      (!a.1, a.2))
    (vectors b)
    (pairBudget b)
    (fun y => countedMatchesProduct_bound z x y)
  simpa only [vectors_length] using h

/-- Counted rejection of all candidate factor pairs. -/
def countedTest (z : Bits b) : Bool × Nat :=
  countedAll (countedSecondFactors z) (vectors b)

theorem countedTest_value (z : Bits b) :
    (countedTest z).1 = test z := by
  unfold countedTest test
  rw [countedAll_value]
  simp only [countedSecondFactors_value]

theorem countedTest_bound (z : Bits b) :
    (countedTest z).2 ≤
      (2^b)^2 * pairBudget b := by
  unfold countedTest
  have h := countedAll_bound
    (countedSecondFactors z)
    (vectors b)
    (2^b * pairBudget b)
    (countedSecondFactors_bound z)
  rw [vectors_length] at h
  calc
    _ ≤ 2^b * (2^b * pairBudget b) := h
    _ = (2^b)^2 * pairBudget b := by ring

theorem countedTest_correct
    (hb : 0 < b) (z : Bits b) :
    (countedTest z).1 = true ↔
      Irreducible (candidate z) := by
  rw [countedTest_value]
  exact test_spec hb z

/-- Counted canonical first-successful modulus search. -/
def countedSearch (b : Nat) :
    Option (Bits b) × Nat :=
  countedFind countedTest (vectors b)

theorem countedSearch_value (b : Nat) :
    (countedSearch b).1 = search b := by
  unfold countedSearch search
  rw [countedFind_value]
  simp only [countedTest_value]

theorem countedSearch_bound (b : Nat) :
    (countedSearch b).2 ≤
      (2^b)^3 * pairBudget b := by
  unfold countedSearch
  have h := countedFind_bound
    countedTest
    (vectors b)
    ((2^b)^2 * pairBudget b)
    (fun z => countedTest_bound z)
  rw [vectors_length] at h
  calc
    _ ≤ 2^b * ((2^b)^2 * pairBudget b) := h
    _ = (2^b)^3 * pairBudget b := by ring

theorem countedSearch_found
    (hb : 0 < b) :
    ∃ z, (countedSearch b).1 = some z ∧
      Irreducible (candidate z) := by
  rw [countedSearch_value]
  exact found hb

/-- Counted deterministic selection with canonical fallback. -/
def countedSelect (b : Nat) : Bits b × Nat :=
  let a := countedSearch b
  (a.1.getD (fun _ => 0), a.2)

theorem countedSelect_value (b : Nat) :
    (countedSelect b).1 = select b := by
  change (countedSearch b).1.getD (fun _ => 0) =
    (search b).getD (fun _ => 0)
  rw [countedSearch_value]

theorem countedSelect_bound (b : Nat) :
    (countedSelect b).2 ≤
      (2^b)^3 * pairBudget b := by
  exact countedSearch_bound b

theorem countedSelect_correct
    (hb : 0 < b) :
    (candidate (countedSelect b).1).Monic ∧
      Irreducible (candidate (countedSelect b).1) ∧
      (candidate (countedSelect b).1).natDegree = b := by
  rw [countedSelect_value]
  exact selected hb

/-- Combined correctness and convolution-work bound. -/
theorem countedSelect_correct_cost
    (hb : 0 < b) :
    (candidate (countedSelect b).1).Monic ∧
      Irreducible (candidate (countedSelect b).1) ∧
      (candidate (countedSelect b).1).natDegree = b ∧
      (countedSelect b).2 ≤
        (2^b)^3 * pairBudget b := by
  obtain ⟨hm, hi, hd⟩ := countedSelect_correct hb
  exact ⟨hm, hi, hd, countedSelect_bound b⟩

end ProjectedCensusFV2SearchCost

#print axioms ProjectedCensusFV2SearchCost.countedAll_value
#print axioms ProjectedCensusFV2SearchCost.countedAll_bound
#print axioms ProjectedCensusFV2SearchCost.countedFind_value
#print axioms ProjectedCensusFV2SearchCost.countedFind_bound
#print axioms ProjectedCensusFV2SearchCost.countedVectors_value
#print axioms ProjectedCensusFV2SearchCost.countedVectors_length
#print axioms ProjectedCensusFV2SearchCost.countedVectors_cost
#print axioms ProjectedCensusFV2SearchCost.countedVectors_bound
#print axioms ProjectedCensusFV2SearchCost.countedConvolution_value
#print axioms ProjectedCensusFV2SearchCost.countedConvolution_cost
#print axioms ProjectedCensusFV2SearchCost.countedCoefficient_value
#print axioms ProjectedCensusFV2SearchCost.countedCoefficient_cost
#print axioms ProjectedCensusFV2SearchCost.countedAll_local_bound
#print axioms ProjectedCensusFV2SearchCost.countedMatchesProduct_value
#print axioms ProjectedCensusFV2SearchCost.countedMatchesProduct_bound
#print axioms ProjectedCensusFV2SearchCost.countedSecondFactors_value
#print axioms ProjectedCensusFV2SearchCost.countedSecondFactors_bound
#print axioms ProjectedCensusFV2SearchCost.countedTest_value
#print axioms ProjectedCensusFV2SearchCost.countedTest_bound
#print axioms ProjectedCensusFV2SearchCost.countedTest_correct
#print axioms ProjectedCensusFV2SearchCost.countedSearch_value
#print axioms ProjectedCensusFV2SearchCost.countedSearch_bound
#print axioms ProjectedCensusFV2SearchCost.countedSearch_found
#print axioms ProjectedCensusFV2SearchCost.countedSelect_value
#print axioms ProjectedCensusFV2SearchCost.countedSelect_bound
#print axioms ProjectedCensusFV2SearchCost.countedSelect_correct
#print axioms ProjectedCensusFV2SearchCost.countedSelect_correct_cost
