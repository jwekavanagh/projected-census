/-
PC-FV2 R1-A through R1-D

Verified scope:
* Deterministic convolution enumeration.
* Counted convolution and recursive construction.
* Value correspondence with canonical array construction.
* Quadratic coefficient arithmetic-operation bound.
* Relative modulus correctness.

Excluded scope:
* Initial base-field element selection cost.
* Index generation and data-structure overhead.
* Concrete field-operation bit complexity.
* Uniform machine simulation.
* End-to-end polynomial-time construction.
-/

import Mathlib.Tactic.Ring
import Research.Combinatorics.ProjectedCensusFV2Array

namespace ProjectedCensusFV2ConvolutionCost

open ProjectedCensusFV2Array
open scoped BigOperators

variable {F : Type} [Field F]

/-- Deterministic enumeration of the antidiagonal. -/
def indices (i : Nat) : List (Nat × Nat) :=
  (List.range (i + 1)).map (fun j => (j, i-j))

theorem indices_length (i : Nat) :
    (indices i).length = i + 1 := by
  simp [indices]

theorem indices_mem (i : Nat) (p : Nat × Nat) :
    p ∈ indices i ↔ p.1 + p.2 = i := by
  rcases p with ⟨a,b⟩
  constructor
  · intro h
    simp only [indices, List.mem_map,
      List.mem_range] at h
    obtain ⟨j,hj,he⟩ := h
    have hja := congrArg Prod.fst he
    have hjb := congrArg Prod.snd he
    simp at hja hjb
    simp
    omega
  · intro h
    simp only [indices, List.mem_map,
      List.mem_range]
    refine ⟨a, ?_, ?_⟩
    · simp at h
      omega
    · congr 1
      simp at h
      omega

theorem indices_nodup (i : Nat) :
    (indices i).Nodup := by
  unfold indices
  apply List.Nodup.map
  · intro a b h
    exact congrArg Prod.fst h
  · exact List.nodup_range

theorem indices_finset (i : Nat) :
    (indices i).toFinset = Finset.antidiagonal i := by
  ext p
  simp [indices_mem]

/-- Explicit recursive arithmetic evaluator. -/
def countedSum (x y : Nat → F) :
    List (Nat × Nat) → F × Nat
  | [] => (0, 0)
  | p :: ps =>
      let r := countedSum x y ps
      (x p.1 * y p.2 + r.1, r.2 + 2)

theorem countedSum_value
    (x y : Nat → F)
    (ps : List (Nat × Nat)) :
    (countedSum x y ps).1 =
      (ps.map fun p => x p.1 * y p.2).sum := by
  induction ps with
  | nil =>
      rfl
  | cons p ps ih =>
      simp [countedSum, ih]

theorem countedSum_cost
    (x y : Nat → F)
    (ps : List (Nat × Nat)) :
    (countedSum x y ps).2 = 2 * ps.length := by
  induction ps with
  | nil =>
      rfl
  | cons p ps ih =>
      simp only [countedSum, ih, List.length_cons]
      omega

/-- List summation agrees with finite-set summation
when the list has no duplicate entries. -/
theorem sum_toFinset
    (f : Nat × Nat → F)
    (ps : List (Nat × Nat))
    (h : ps.Nodup) :
    (ps.map f).sum = ∑ p ∈ ps.toFinset, f p := by
  induction ps with
  | nil =>
      simp
  | cons p ps ih =>
      have hn := List.nodup_cons.mp h
      have hm : p ∉ ps.toFinset := by
        simpa using hn.1
      rw [List.map_cons, List.sum_cons,
        List.toFinset_cons,
        Finset.sum_insert hm, ih hn.2]

/-- Fully executable convolution evaluator. -/
def countedProduct
    (x y : Nat → F) (i : Nat) : F × Nat :=
  countedSum x y (indices i)

theorem countedProduct_value
    (x y : Nat → F) (i : Nat) :
    (countedProduct x y i).1 =
      ProjectedCensusFV2Array.product x y i := by
  unfold countedProduct
  rw [countedSum_value]
  rw [sum_toFinset _ _ (indices_nodup i)]
  rw [indices_finset]
  rfl

theorem countedProduct_cost
    (x y : Nat → F) (i : Nat) :
    (countedProduct x y i).2 = 2 * (i + 1) := by
  unfold countedProduct
  rw [countedSum_cost, indices_length]

theorem countedProduct_bound
    (x y : Nat → F) (i d : Nat)
    (hi : i ≤ d) :
    (countedProduct x y i).2 ≤ 2 * (d + 1) := by
  rw [countedProduct_cost]
  omega

def countedFirst
    (x y : Nat → F) (i : Nat) : F × Nat :=
  let a := countedProduct x x i
  let b := countedProduct y y i
  (a.1 + b.1, a.2 + b.2 + 1)

theorem countedFirst_value
    (x y : Nat → F) (i : Nat) :
    (countedFirst x y i).1 =
      ProjectedCensusFV2Array.product x x i +
      ProjectedCensusFV2Array.product y y i := by
  simp [countedFirst, countedProduct_value]

theorem countedFirst_cost
    (x y : Nat → F) (i : Nat) :
    (countedFirst x y i).2 = 4 * (i + 1) + 1 := by
  simp only [countedFirst, countedProduct_cost]
  omega

theorem combined_index_cost
    (x y : Nat → F) (i : Nat) :
    (countedFirst x y i).2 +
      (countedProduct x y i).2 =
      6 * (i + 1) + 1 := by
  rw [countedFirst_cost, countedProduct_cost]
  omega

theorem combined_index_bound
    (x y : Nat → F) (i d : Nat)
    (hi : i ≤ d) :
    (countedFirst x y i).2 +
      (countedProduct x y i).2 ≤
      6 * (d + 1) + 1 := by
  rw [combined_index_cost]
  omega

end ProjectedCensusFV2ConvolutionCost

#print axioms ProjectedCensusFV2ConvolutionCost.indices_length
#print axioms ProjectedCensusFV2ConvolutionCost.indices_mem
#print axioms ProjectedCensusFV2ConvolutionCost.indices_nodup
#print axioms ProjectedCensusFV2ConvolutionCost.indices_finset
#print axioms ProjectedCensusFV2ConvolutionCost.sum_toFinset
#print axioms ProjectedCensusFV2ConvolutionCost.countedSum_value
#print axioms ProjectedCensusFV2ConvolutionCost.countedSum_cost
#print axioms ProjectedCensusFV2ConvolutionCost.countedProduct_value
#print axioms ProjectedCensusFV2ConvolutionCost.countedProduct_cost
#print axioms ProjectedCensusFV2ConvolutionCost.countedProduct_bound
#print axioms ProjectedCensusFV2ConvolutionCost.countedFirst_value
#print axioms ProjectedCensusFV2ConvolutionCost.countedFirst_cost
#print axioms ProjectedCensusFV2ConvolutionCost.combined_index_cost
#print axioms ProjectedCensusFV2ConvolutionCost.combined_index_bound

namespace ProjectedCensusFV2ConstructionCost

open ProjectedCensusFV2Array
open ProjectedCensusFV2ConvolutionCost
open scoped BigOperators

variable {F : Type} [Field F]

/-- Materialize coefficient values and counters together. -/
def countedStore (d : Nat) (f : Nat → F × Nat) :
    (Nat → F) × Nat :=
  let v := Vector.ofFn
    (fun i : Fin (d+1) => f i.val)
  (fun i => if h : i < d+1 then v[i].1 else 0,
   ∑ i : Fin (d+1), (v[i]).2)

theorem countedStore_value
    (d : Nat) (f : Nat → F × Nat) :
    (countedStore d f).1 =
      store d (fun i => (f i).1) := by
  funext i
  by_cases h : i < d+1
  · simp [countedStore, store, h]
  · simp [countedStore, store, h]

theorem countedStore_cost
    (d : Nat) (f : Nat → F × Nat) :
    (countedStore d f).2 =
      ∑ i : Fin (d+1), (f i.val).2 := by
  simp [countedStore]

theorem countedStore_bound
    (d B : Nat) (f : Nat → F × Nat)
    (h : ∀ i ≤ d, (f i).2 ≤ B) :
    (countedStore d f).2 ≤ (d+1)*B := by
  rw [countedStore_cost]
  calc
    (∑ i : Fin (d+1), (f i.val).2)
        ≤ ∑ _i : Fin (d+1), B := by
      apply Finset.sum_le_sum
      intro i hi
      exact h i.val (by omega)
    _ = (d+1)*B := by simp

/-- One construction level, including both vectors. -/
def countedLevel
    (d : Nat) (x y : Nat → F) :
    ((Nat → F) × (Nat → F)) × Nat :=
  let u := countedStore d (countedFirst x y)
  let v := countedStore d (countedProduct x y)
  ((u.1,v.1),u.2+v.2)

theorem countedLevel_value
    (d : Nat) (x y : Nat → F) :
    (countedLevel d x y).1 =
      (store d (fun i =>
        product x x i + product y y i),
       store d (product x y)) := by
  simp only [countedLevel, countedStore_value]
  simp only [countedFirst_value, countedProduct_value]

theorem countedLevel_bound
    (d : Nat) (x y : Nat → F) :
    (countedLevel d x y).2 ≤
      (d+1)*(6*(d+1)+1) := by
  have hu := countedStore_bound d
    (4*(d+1)+1) (countedFirst x y) (by
      intro i hi
      rw [countedFirst_cost]
      omega)
  have hv := countedStore_bound d
    (2*(d+1)) (countedProduct x y) (by
      intro i hi
      rw [countedProduct_cost]
      omega)
  unfold countedLevel
  calc
    _ ≤ (d+1)*(4*(d+1)+1) +
        (d+1)*(2*(d+1)) :=
      Nat.add_le_add hu hv
    _ = (d+1)*(6*(d+1)+1) := by ring

/-- Recursive construction using counted levels. -/
def countedBuild (F : Type) [Field F] :
    Nat → ((Nat → F) × (Nat → F)) × Nat
  | 0 =>
    ((fun i => if i = 1 then 1 else 0,
      fun i => if i = 0 then 1 else 0),0)
  | n+1 =>
    let p := countedBuild F n
    let r := countedLevel (2^(n+1)) p.1.1 p.1.2
    (r.1,p.2+r.2)

theorem countedBuild_value
    (F : Type) [Field F] (n : Nat) :
    (countedBuild F n).1 = build F n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [countedBuild, countedLevel_value, ih, build]

/-- Arithmetic budget for successive doubling levels. -/
def buildBudget : Nat → Nat
  | 0 => 0
  | n+1 =>
    buildBudget n +
      (2^(n+1)+1)*(6*(2^(n+1)+1)+1)

theorem countedBuild_bound
    (F : Type) [Field F] (n : Nat) :
    (countedBuild F n).2 ≤ buildBudget n := by
  induction n with
  | zero => simp [countedBuild, buildBudget]
  | succ n ih =>
    simp only [countedBuild, buildBudget]
    exact Nat.add_le_add ih (countedLevel_bound _ _ _)

/-- Final modulus coefficient materialization. -/
def countedCoefficients (a : F) (n : Nat) :
    (Nat → F) × Nat :=
  let p := countedBuild F n
  let r := countedStore (2^n)
    (fun i => (p.1.1 i - a*p.1.2 i,2))
  (r.1,p.2+r.2)

theorem countedCoefficients_value
    (a : F) (n : Nat) :
    (countedCoefficients a n).1 =
      coefficients a n := by
  simp only [countedCoefficients, countedStore_value,
    countedBuild_value, coefficients]

theorem countedCoefficients_bound
    (a : F) (n : Nat) :
    (countedCoefficients a n).2 ≤
      buildBudget n + 2*(2^n+1) := by
  unfold countedCoefficients
  apply Nat.add_le_add (countedBuild_bound F n)
  rw [countedStore_cost]
  simp [Nat.mul_comm]

end ProjectedCensusFV2ConstructionCost

#print axioms ProjectedCensusFV2ConstructionCost.countedStore_value
#print axioms ProjectedCensusFV2ConstructionCost.countedStore_cost
#print axioms ProjectedCensusFV2ConstructionCost.countedStore_bound
#print axioms ProjectedCensusFV2ConstructionCost.countedLevel_value
#print axioms ProjectedCensusFV2ConstructionCost.countedLevel_bound
#print axioms ProjectedCensusFV2ConstructionCost.countedBuild_value
#print axioms ProjectedCensusFV2ConstructionCost.countedBuild_bound
#print axioms ProjectedCensusFV2ConstructionCost.countedCoefficients_value
#print axioms ProjectedCensusFV2ConstructionCost.countedCoefficients_bound


namespace ProjectedCensusFV2ArithmeticBudget

def convolutionCost (i : Nat) : Nat :=
  2 * (i + 1)

def levelCost (d : Nat) : Nat :=
  (d + 1) * (3 * convolutionCost d + 1)

theorem levelCost_bound (d : Nat) :
    levelCost d <= 7 * (d + 1)^2 := by
  have h : 3 * convolutionCost d + 1 <= 7 * (d + 1) := by
    unfold convolutionCost
    omega
  calc
    levelCost d
        <= (d + 1) * (7 * (d + 1)) :=
      Nat.mul_le_mul_left _ h
    _ = 7 * (d + 1)^2 := by
      simp [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm]

def buildCost : Nat -> Nat
  | 0 => 0
  | n + 1 => buildCost n + levelCost (2^(n+1))

theorem doubling_bound (d : Nat) (hd : 1 <= d) :
    40*d^2 + 7*(2*d+1)^2 <= 40*(2*d)^2 := by
  have h : 2*d+1 <= 3*d := by omega
  have hs : (2*d+1)^2 <= (3*d)^2 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    exact Nat.mul_le_mul h h
  have hm := Nat.mul_le_mul_left 7 hs
  have he : (3*d)^2 = 9*d^2 := by
    simp [Nat.pow_succ, Nat.mul_assoc,
      Nat.mul_comm, Nat.mul_left_comm]
  have he2 : (2*d)^2 = 4*d^2 := by
    simp [Nat.pow_succ, Nat.mul_assoc,
      Nat.mul_comm, Nat.mul_left_comm]
  rw [he] at hm
  rw [he2]
  have hm' : 7*(2*d+1)^2 <= 63*d^2 := by
    simpa only [← Nat.mul_assoc] using hm
  calc
    40*d^2 + 7*(2*d+1)^2
        <= 40*d^2 + 63*d^2 :=
      Nat.add_le_add_left hm' _
    _ <= 160*d^2 := by omega
    _ = 40*(4*d^2) := by
      rw [← Nat.mul_assoc]

theorem buildCost_bound (n : Nat) :
    buildCost n <= 40 * (2^n)^2 := by
  induction n with
  | zero =>
      decide
  | succ n ih =>
      have hp : 1 <= (2 : Nat)^n :=
        Nat.pow_pos (by decide)
      have hl := levelCost_bound (2^(n+1))
      have hd := doubling_bound (2^n) hp
      rw [Nat.pow_succ] at hl
      rw [Nat.mul_comm (2^n) 2] at hl
      simp only [buildCost, Nat.pow_succ]
      rw [Nat.mul_comm (2^n) 2]
      exact Nat.le_trans (Nat.add_le_add ih hl) hd

def coefficientCost (n : Nat) : Nat :=
  buildCost n + 2 * (2^n + 1)

theorem coefficient_overhead_bound (d : Nat)
    (hd : 1 <= d) :
    2 * (d+1) <= 4*d^2 := by
  have h : d <= d*d := by
    have hh := Nat.mul_le_mul_left d hd
    simpa using hh
  have hs : d^2 = d*d := by
    simp [Nat.pow_succ]
  rw [hs]
  omega

theorem coefficientCost_bound (n : Nat) :
    coefficientCost n <= 44 * (2^n)^2 := by
  have hb := buildCost_bound n
  have hp : 1 <= (2 : Nat)^n :=
    Nat.pow_pos (by decide)
  have hc := coefficient_overhead_bound (2^n) hp
  unfold coefficientCost
  omega

end ProjectedCensusFV2ArithmeticBudget

#print axioms ProjectedCensusFV2ArithmeticBudget.levelCost_bound
#print axioms ProjectedCensusFV2ArithmeticBudget.doubling_bound
#print axioms ProjectedCensusFV2ArithmeticBudget.buildCost_bound
#print axioms ProjectedCensusFV2ArithmeticBudget.coefficient_overhead_bound
#print axioms ProjectedCensusFV2ArithmeticBudget.coefficientCost_bound

namespace ProjectedCensusFV2QuadraticCost

open ProjectedCensusFV2Array
open ProjectedCensusFV2ConstructionCost
open ProjectedCensusFV2ArithmeticBudget

variable {F : Type} [Field F]

/-- The independently verified arithmetic recurrence
is exactly the budget used by the counted construction. -/
theorem buildBudget_eq (n : Nat) :
    buildBudget n = buildCost n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [buildBudget, buildCost, ih,
      levelCost, convolutionCost]
    ring

/-- Quadratic field-operation bound for the
counted recursive construction. -/
theorem countedBuild_quadratic
    (F : Type) [Field F] (n : Nat) :
    (countedBuild F n).2 ≤ 40 * (2^n)^2 := by
  have h := countedBuild_bound F n
  rw [buildBudget_eq] at h
  exact le_trans h (buildCost_bound n)

/-- Quadratic field-operation bound for the
final modulus coefficient construction. -/
theorem countedCoefficients_quadratic
    (a : F) (n : Nat) :
    (countedCoefficients a n).2 ≤ 44 * (2^n)^2 := by
  have h := countedCoefficients_bound a n
  rw [buildBudget_eq] at h
  exact le_trans h (coefficientCost_bound n)

/-- Simultaneous value correctness and arithmetic bound. -/
theorem countedCoefficients_correct_cost
    (a : F) (n : Nat) :
    (countedCoefficients a n).1 = coefficients a n ∧
    (countedCoefficients a n).2 ≤ 44 * (2^n)^2 :=
  ⟨countedCoefficients_value a n,
   countedCoefficients_quadratic a n⟩

/-- The counted coefficients represent the canonical
relative modulus polynomial. -/
theorem countedCoefficients_represents
    (a : F) (n : Nat) :
    Represents (countedCoefficients a n).1
      (ProjectedCensusFV2Rational.modulus a n) := by
  rw [countedCoefficients_value]
  exact coefficients_spec a n

/-- Counted coefficient construction after the
initial base-field element has been selected. -/
def countedRelative [DecidableEq F]
    (xs : List F) (n : Nat) :
    (Nat → F) × Nat :=
  countedCoefficients
    (ProjectedCensusFV2Reciprocal.initial xs) n

theorem countedRelative_value [DecidableEq F]
    (xs : List F) (n : Nat) :
    (countedRelative xs n).1 = relative xs n := by
  unfold countedRelative relative
  exact countedCoefficients_value (ProjectedCensusFV2Reciprocal.initial xs) n

theorem countedRelative_quadratic [DecidableEq F]
    (xs : List F) (n : Nat) :
    (countedRelative xs n).2 ≤ 44 * (2^n)^2 := by
  exact countedCoefficients_quadratic (ProjectedCensusFV2Reciprocal.initial xs) n

/-- Combined relative modulus correctness and
coefficient-construction arithmetic bound.

The cost excludes selection of the initial element,
field-operation bit costs, and data-structure overhead. -/
theorem countedRelative_correct_cost
    [Fintype F] [DecidableEq F]
    (two : (1 : F) + 1 = 0)
    (xs : List F)
    (full : ∀ x, x ∈ xs)
    (n : Nat) :
    ∃ E : Polynomial F,
      Represents (countedRelative xs n).1 E ∧
      E.Monic ∧
      Irreducible E ∧
      E.natDegree = 2^n ∧
      (countedRelative xs n).2 ≤ 44 * (2^n)^2 := by
  obtain ⟨E,hrep,hmon,hirr,hdeg⟩ :=
    relative_spec two xs full n
  refine ⟨E,?_,hmon,hirr,hdeg,
    countedRelative_quadratic xs n⟩
  rw [countedRelative_value]
  exact hrep

end ProjectedCensusFV2QuadraticCost

#print axioms ProjectedCensusFV2QuadraticCost.buildBudget_eq
#print axioms ProjectedCensusFV2QuadraticCost.countedBuild_quadratic
#print axioms ProjectedCensusFV2QuadraticCost.countedCoefficients_quadratic
#print axioms ProjectedCensusFV2QuadraticCost.countedCoefficients_correct_cost
#print axioms ProjectedCensusFV2QuadraticCost.countedCoefficients_represents
#print axioms ProjectedCensusFV2QuadraticCost.countedRelative_value
#print axioms ProjectedCensusFV2QuadraticCost.countedRelative_quadratic
#print axioms ProjectedCensusFV2QuadraticCost.countedRelative_correct_cost
