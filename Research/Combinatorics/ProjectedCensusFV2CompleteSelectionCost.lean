import Research.Combinatorics.ProjectedCensusFV2ConcreteSelectionCost
import Research.Combinatorics.ProjectedCensusFV2Uniform
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace ProjectedCensusFV2CompleteSelectionCost

open Polynomial
open ProjectedCensusFV2Search
open ProjectedCensusFV2SearchCost
open ProjectedCensusFV2Shift
open ProjectedCensusFV2ShiftCost
open ProjectedCensusFV2Explicit
open ProjectedCensusFV2Parameter
open ProjectedCensusFV2Reciprocal
open ProjectedCensusFV2InitialCost
open ProjectedCensusFV2ConcreteSelectionCost

variable {b : Nat}

/-!
Concrete reciprocal-element selection.

All multiplication, addition, equality, inversion,
and enumeration-entry charges are obtained from
the previously verified counted evaluators.

These remain logical charges rather than a complete
machine execution model.
-/

/-! Canonical field enumeration correspondence. -/

theorem canonicalEnumeration_get
    (b : Nat) (i : Fin (2^b)) :
    order b i =
      (vectors b).get
        (Fin.cast (vectors_length b).symm i) := by
  rfl

theorem canonicalEnumeration_value (b : Nat) :
    List.ofFn (order b) = vectors b := by
  apply List.ext_get
  · simp [vectors_length]
  · intro n h1 h2
    rw [List.get_ofFn]
    rfl

theorem countedEnumeration_canonical (b : Nat) :
    (countedVectors b).1 = List.ofFn (order b) := by
  rw [countedVectors_value, canonicalEnumeration_value]

theorem canonicalEnumeration_length (b : Nat) :
    (List.ofFn (order b)).length = 2^b := by
  simp

theorem canonicalEnumeration_complete
    (b : Nat) (x : Bits b) :
    x ∈ List.ofFn (order b) := by
  rw [canonicalEnumeration_value]
  exact vectors_full x

theorem canonicalEnumeration_nodup (b : Nat) :
    (List.ofFn (order b)).Nodup := by
  exact List.nodup_ofFn.mpr (order b).injective

/-! Concrete Artin map and comparison. -/

def binaryArtin (z x : Bits b) : Bits b × Nat :=
  let square := countedMul z x x
  let result := countedAdd square.1 x
  (result.1, total square.2 + total result.2)

theorem binaryArtin_value (z x : Bits b) :
    (binaryArtin z x).1 = mul z x x + x := by
  simp only [binaryArtin,
    countedMul_value, countedAdd_value, cache_eq]

theorem binaryArtin_field
    (hb : 0 < b) (z : Bits b)
    (irr : Irreducible (candidate z))
    (x : Bits b) :
    letI := binaryField hb z irr
    (binaryArtin z x).1 = artin x := by
  letI F : Field (Bits b) := binaryField hb z irr
  rw [binaryArtin_value]
  unfold artin
  rw [@pow_two (Bits b) F.toMonoid x]
  rfl

def artinBudget (b : Nat) : Nat :=
  16*b^2+4*b

theorem binaryArtin_bound
    (hb : 0 < b) (z x : Bits b) :
    (binaryArtin z x).2 ≤ artinBudget b := by
  have hm := countedMul_quadratic hb z x x
  have ha := countedAdd_total (countedMul z x x).1 x
  change total (countedMul z x x).2 +
    total (countedAdd (countedMul z x x).1 x).2 ≤
      16*b^2+4*b
  omega

def binaryOutsideComparison
    (z a x : Bits b) : Bool × Nat :=
  let result := binaryArtin z x
  let comparison := countedEqual result.1 a
  (!comparison.1, result.2+comparison.2)

theorem binaryOutsideComparison_value
    (z a x : Bits b) :
    (binaryOutsideComparison z a x).1 =
      decide (mul z x x+x ≠ a) := by
  simp [binaryOutsideComparison,
    countedEqual_value, binaryArtin_value]

theorem binaryOutsideComparison_field
    (hb : 0 < b) (z : Bits b)
    (irr : Irreducible (candidate z))
    (a x : Bits b) :
    letI := binaryField hb z irr
    (binaryOutsideComparison z a x).1 =
      decide (artin x ≠ a) := by
  letI F : Field (Bits b) := binaryField hb z irr
  have ha := binaryArtin_field hb z irr x
  rw [binaryArtin_value] at ha
  rw [binaryOutsideComparison_value, ha]

def comparisonBudget (b : Nat) : Nat :=
  16*b^2+5*b

theorem binaryOutsideComparison_bound
    (hb : 0 < b) (z a x : Bits b) :
    (binaryOutsideComparison z a x).2 ≤
      comparisonBudget b := by
  have ha := binaryArtin_bound hb z x
  have he := countedEqual_bound
    (binaryArtin z x).1 a
  change (binaryArtin z x).2 +
    (countedEqual (binaryArtin z x).1 a).2 ≤
      16*b^2+5*b
  unfold artinBudget at ha
  omega

/-! Outside testing with accumulated binary charges. -/

def binaryOutside (z a : Bits b)
    (xs : List (Bits b)) : Bool × Nat :=
  countedAll (binaryOutsideComparison z a) xs

theorem binaryOutside_value
    (hb : 0 < b) (z : Bits b)
    (irr : Irreducible (candidate z))
    (a : Bits b) (xs : List (Bits b)) :
    letI := binaryField hb z irr
    (binaryOutside z a xs).1 = outsideTest a xs := by
  letI := binaryField hb z irr
  unfold binaryOutside
  rw [countedAll_value, outsideTest_all]
  simp only [binaryOutsideComparison_field hb z irr]

theorem binaryOutside_bound
    (hb : 0 < b) (z a : Bits b)
    (xs : List (Bits b)) :
    (binaryOutside z a xs).2 ≤
      xs.length*comparisonBudget b := by
  unfold binaryOutside
  exact countedAll_bound
    (binaryOutsideComparison z a)
    xs
    (comparisonBudget b)
    (binaryOutsideComparison_bound hb z a)

/-!
The inverse is evaluated only when the first
outside test succeeds.
-/

def binaryReciprocal
    (z : Bits b) (xs : List (Bits b))
    (a : Bits b) : Bool × Nat :=
  let first := binaryOutside z a xs
  if first.1 then
    let inv := countedInverse z a
    let second := binaryOutside z inv.1 xs
    (second.1, first.2+inv.2+second.2)
  else
    (false, first.2)

theorem binaryReciprocal_value
    (hb : 0 < b) (z : Bits b)
    (irr : Irreducible (candidate z))
    (xs : List (Bits b)) (a : Bits b) :
    letI F : Field (Bits b) := binaryField hb z irr
    letI : Inv (Bits b) := F.toInv
    (binaryReciprocal z xs a).1 =
      (outsideTest a xs && outsideTest a⁻¹ xs) := by
  letI F : Field (Bits b) := binaryField hb z irr
  letI : Inv (Bits b) := F.toInv
  have hi : (countedInverse z a).1 = inverse z a :=
    countedInverse_value z a
  have hinv : inverse z a = a⁻¹ := by
    rfl
  cases h : outsideTest a xs <;>
    simp [binaryReciprocal,
      binaryOutside_value hb z irr, h, hi, hinv]

def reciprocalBudget (b l : Nat) : Nat :=
  2*l*comparisonBudget b+inverseBudget b

theorem binaryReciprocal_bound
    (hb : 0 < b) (z : Bits b)
    (xs : List (Bits b)) (a : Bits b) :
    (binaryReciprocal z xs a).2 ≤
      reciprocalBudget b xs.length := by
  have h1 := binaryOutside_bound hb z a xs
  have hi := countedInverse_bound hb z a
  have h2 := binaryOutside_bound hb z
    (countedInverse z a).1 xs
  cases h : (binaryOutside z a xs).1 <;>
    simp only [binaryReciprocal, h,
      Bool.false_eq_true, ite_false, ite_true]
  all_goals
    unfold reciprocalBudget
    rw [Nat.mul_assoc, Nat.two_mul]
    omega

/-!
Enumerate the field once for the outer search.
The same enumerated list is passed to the
reciprocal tests. Each invoked inversion includes
its own enumeration and attempted multiplication
charges.
-/

def binaryInitial (z : Bits b) : Bits b × Nat :=
  let entries := countedVectors b
  let result :=
    countedFind (binaryReciprocal z entries.1) entries.1
  (result.1.getD 0, entries.2+result.2)

theorem binaryInitial_value
    (hb : 0 < b) (z : Bits b)
    (irr : Irreducible (candidate z)) :
    letI := binaryField hb z irr
    (binaryInitial z).1 = initial (vectors b) := by
  letI F : Field (Bits b) := binaryField hb z irr
  letI : Inv (Bits b) := F.toInv
  unfold initial
  change
    (countedFind
      (binaryReciprocal z (countedVectors b).1)
      (countedVectors b).1).1.getD 0 =
      (firstGood
        (fun a => outsideTest a (vectors b) &&
          outsideTest a⁻¹ (vectors b))
        (vectors b)).getD 0
  rw [countedFind_value, countedVectors_value,
    firstGood_find]
  simp only [binaryReciprocal_value hb z irr]

theorem binaryInitial_canonical
    (hb : 0 < b) (z : Bits b)
    (irr : Irreducible (candidate z)) :
    letI := binaryField hb z irr
    (binaryInitial z).1 =
      initial (List.ofFn (order b)) := by
  letI := binaryField hb z irr
  rw [canonicalEnumeration_value]
  exact binaryInitial_value hb z irr

def initialBudget (b : Nat) : Nat :=
  2*2^b+2^b*reciprocalBudget b (2^b)

theorem binaryInitial_bound
    (hb : 0 < b) (z : Bits b) :
    (binaryInitial z).2 ≤ initialBudget b := by
  have he := countedVectors_bound b
  have hs := countedFind_bound
    (binaryReciprocal z (countedVectors b).1)
    (countedVectors b).1
    (reciprocalBudget b (countedVectors b).1.length)
    (binaryReciprocal_bound hb z (countedVectors b).1)
  rw [countedVectors_length] at hs
  unfold binaryInitial initialBudget
  exact Nat.add_le_add he hs

theorem binaryInitial_correct
    (hb : 0 < b) (z : Bits b)
    (irr : Irreducible (candidate z)) :
    letI F : Field (Bits b) := binaryField hb z irr
    letI : Inv (Bits b) := F.toInv
    Outside (binaryInitial z).1 ∧
      Outside ((binaryInitial z).1)⁻¹ := by
  letI F : Field (Bits b) := binaryField hb z irr
  letI : One (Bits b) := F.toOne
  letI : OfNat (Bits b) 1 := One.toOfNat1
  letI : Inv (Bits b) := F.toInv
  have two :
      @OfNat.ofNat (Bits b) 1
        (@One.toOfNat1 (Bits b) F.toOne) +
      @OfNat.ofNat (Bits b) 1
        (@One.toOfNat1 (Bits b) F.toOne) = 0 := by
    change unit b + unit b = (0 : Bits b)
    funext i
    exact (show ∀ a : ZMod 2, a+a = 0 by decide) _
  rw [binaryInitial_value hb z irr]
  exact initial_spec two (vectors b) vectors_full

theorem binaryInitial_correct_cost
    (hb : 0 < b) (z : Bits b)
    (irr : Irreducible (candidate z)) :
    letI F : Field (Bits b) := binaryField hb z irr
    letI : Inv (Bits b) := F.toInv
    Outside (binaryInitial z).1 ∧
      Outside ((binaryInitial z).1)⁻¹ ∧
      (binaryInitial z).2 ≤ initialBudget b := by
  letI F : Field (Bits b) := binaryField hb z irr
  letI : Inv (Bits b) := F.toInv
  exact ⟨(binaryInitial_correct hb z irr).1,
    (binaryInitial_correct hb z irr).2,
    binaryInitial_bound hb z⟩

/-!
Combined evaluator: the selected modulus is passed
directly to the concrete initial-element search.
-/

def completeSelection (b : Nat) :
    (Bits b × Bits b) × Nat :=
  let modulus := fullSelect b
  let element := binaryInitial modulus.1
  ((modulus.1, element.1), modulus.2+element.2)

theorem completeSelection_modulus (b : Nat) :
    (completeSelection b).1.1 = select b := by
  exact fullSelect_value b

theorem completeSelection_element
    (hb : 0 < b) :
    letI := binaryField hb (select b) (selected hb).2.1
    (completeSelection b).1.2 =
      initial (List.ofFn (order b)) := by
  letI := binaryField hb (select b) (selected hb).2.1
  change (binaryInitial (fullSelect b).1).1 =
    initial (List.ofFn (order b))
  rw [fullSelect_value]
  exact binaryInitial_canonical hb
    (select b) (selected hb).2.1

theorem completeSelection_correct
    (hb : 0 < b) :
    letI F : Field (Bits b) :=
      binaryField hb (select b) (selected hb).2.1
    letI : Inv (Bits b) := F.toInv
    (candidate (completeSelection b).1.1).Monic ∧
      Irreducible (candidate (completeSelection b).1.1) ∧
      (candidate (completeSelection b).1.1).natDegree = b ∧
      Outside (completeSelection b).1.2 ∧
      Outside ((completeSelection b).1.2)⁻¹ := by
  letI F : Field (Bits b) :=
    binaryField hb (select b) (selected hb).2.1
  letI : Inv (Bits b) := F.toInv
  have hm := selected hb
  have hi := binaryInitial_correct hb
    (select b) (selected hb).2.1
  rw [completeSelection_modulus]
  change
    (candidate (select b)).Monic ∧
      Irreducible (candidate (select b)) ∧
      (candidate (select b)).natDegree = b ∧
      Outside (binaryInitial (fullSelect b).1).1 ∧
      Outside ((binaryInitial (fullSelect b).1).1)⁻¹
  rw [fullSelect_value]
  exact ⟨hm.1, hm.2.1, hm.2.2, hi.1, hi.2⟩

theorem completeSelection_bound
    (hb : 0 < b) :
    (completeSelection b).2 ≤
      fullSearchBudget b+initialBudget b := by
  change (fullSelect b).2 +
    (binaryInitial (fullSelect b).1).2 ≤
      fullSearchBudget b+initialBudget b
  exact Nat.add_le_add
    (fullSearch_bound b)
    (binaryInitial_bound hb (fullSelect b).1)

end ProjectedCensusFV2CompleteSelectionCost


namespace ProjectedCensusFV2CompleteSelectionTransfer

open ProjectedCensusFV2InputCost
open ProjectedCensusFV2SelectionTransfer
open ProjectedCensusFV2ConcreteSelectionCost
open ProjectedCensusFV2ConcreteTransfer
open ProjectedCensusFV2CompleteSelectionCost
open ProjectedCensusFV2Search

/-! Eliminate all width and field-cardinality parameters. -/

theorem comparison_input_bound (s : List Bool) :
    comparisonBudget (baseWidth s) ≤
      1064*(originalSize s)^2 := by
  have hw := baseWidth_linear s
  have hp := originalSize_positive s
  have h2 := Nat.mul_le_mul hw hw
  have hm : originalSize s ≤ (originalSize s)^2 := by
    nlinarith
  unfold comparisonBudget
  nlinarith

theorem inverseBudget_input_bound (s : List Bool) :
    inverseBudget (baseWidth s) ≤
      66176*(originalSize s)^4 := by
  have hq := cardinalityBudget_correct s
  have ht := inverseTestBudget_input_bound s
  calc
    _ ≤ cardinalityBudget s*
          (1034*(originalSize s)^2) :=
      Nat.mul_le_mul hq ht
    _ = _ := by
      unfold cardinalityBudget
      ring

theorem reciprocal_input_bound (s : List Bool) :
    reciprocalBudget (baseWidth s)
      (2^(baseWidth s)) ≤
        202368*(originalSize s)^4 := by
  have hq := cardinalityBudget_correct s
  have hc := comparison_input_bound s
  have hi := inverseBudget_input_bound s
  have hq' :
      2*2^(baseWidth s) ≤
        2*cardinalityBudget s := by omega
  have hp := Nat.mul_le_mul hq' hc
  unfold reciprocalBudget
  calc
    _ ≤ 2*cardinalityBudget s*
          (1064*(originalSize s)^2)+
          66176*(originalSize s)^4 :=
      Nat.add_le_add hp hi
    _ = _ := by
      unfold cardinalityBudget
      ring

theorem initialBudget_input_bound (s : List Bool) :
    initialBudget (baseWidth s) ≤
      128*(originalSize s)^2+
        12951552*(originalSize s)^6 := by
  have hq := cardinalityBudget_correct s
  have hr := reciprocal_input_bound s
  have hq' :
      2*2^(baseWidth s) ≤
        2*cardinalityBudget s := by omega
  unfold initialBudget
  calc
    _ ≤ 2*cardinalityBudget s+
          cardinalityBudget s*
            (202368*(originalSize s)^4) :=
      Nat.add_le_add hq' (Nat.mul_le_mul hq hr)
    _ = _ := by
      unfold cardinalityBudget
      ring

theorem binaryInitial_input_bound
    (s : List Bool) (z : Bits (baseWidth s)) :
    (binaryInitial z).2 ≤
      128*(originalSize s)^2+
        12951552*(originalSize s)^6 := by
  exact le_trans
    (binaryInitial_bound (baseWidth_positive s) z)
    (initialBudget_input_bound s)

theorem completeSelection_input_bound
    (s : List Bool) :
    (completeSelection (baseWidth s)).2 ≤
      75759616*(originalSize s)^8+
      2*cardinalityBudget s*
        (1+cardinalityBudget s+(cardinalityBudget s)^2)+
      128*(originalSize s)^2+
      12951552*(originalSize s)^6 := by
  have hm := fullSelect_input_bound s
  have hi := binaryInitial_input_bound s
    (fullSelect (baseWidth s)).1
  change (fullSelect (baseWidth s)).2 +
    (binaryInitial (fullSelect (baseWidth s)).1).2 ≤ _
  omega

theorem completeSelection_polynomial_bound
    (s : List Bool) :
    (completeSelection (baseWidth s)).2 ≤
      75759616*(originalSize s)^8+
      13475840*(originalSize s)^6+
      8192*(originalSize s)^4+
      256*(originalSize s)^2 := by
  calc
    _ ≤ 75759616*(originalSize s)^8+
        2*cardinalityBudget s*
          (1+cardinalityBudget s+(cardinalityBudget s)^2)+
        128*(originalSize s)^2+
        12951552*(originalSize s)^6 :=
      completeSelection_input_bound s
    _ = _ := by
      unfold cardinalityBudget
      ring

end ProjectedCensusFV2CompleteSelectionTransfer

#print axioms ProjectedCensusFV2CompleteSelectionCost.canonicalEnumeration_get
#print axioms ProjectedCensusFV2CompleteSelectionCost.canonicalEnumeration_value
#print axioms ProjectedCensusFV2CompleteSelectionCost.countedEnumeration_canonical
#print axioms ProjectedCensusFV2CompleteSelectionCost.canonicalEnumeration_length
#print axioms ProjectedCensusFV2CompleteSelectionCost.canonicalEnumeration_complete
#print axioms ProjectedCensusFV2CompleteSelectionCost.canonicalEnumeration_nodup
#print axioms ProjectedCensusFV2CompleteSelectionCost.binaryArtin_value
#print axioms ProjectedCensusFV2CompleteSelectionCost.binaryArtin_field
#print axioms ProjectedCensusFV2CompleteSelectionCost.binaryArtin_bound
#print axioms ProjectedCensusFV2CompleteSelectionCost.binaryOutsideComparison_value
#print axioms ProjectedCensusFV2CompleteSelectionCost.binaryOutsideComparison_field
#print axioms ProjectedCensusFV2CompleteSelectionCost.binaryOutsideComparison_bound
#print axioms ProjectedCensusFV2CompleteSelectionCost.binaryOutside_value
#print axioms ProjectedCensusFV2CompleteSelectionCost.binaryOutside_bound
#print axioms ProjectedCensusFV2CompleteSelectionCost.binaryReciprocal_value
#print axioms ProjectedCensusFV2CompleteSelectionCost.binaryReciprocal_bound
#print axioms ProjectedCensusFV2CompleteSelectionCost.binaryInitial_value
#print axioms ProjectedCensusFV2CompleteSelectionCost.binaryInitial_canonical
#print axioms ProjectedCensusFV2CompleteSelectionCost.binaryInitial_bound
#print axioms ProjectedCensusFV2CompleteSelectionCost.binaryInitial_correct
#print axioms ProjectedCensusFV2CompleteSelectionCost.binaryInitial_correct_cost
#print axioms ProjectedCensusFV2CompleteSelectionCost.completeSelection_modulus
#print axioms ProjectedCensusFV2CompleteSelectionCost.completeSelection_element
#print axioms ProjectedCensusFV2CompleteSelectionCost.completeSelection_correct
#print axioms ProjectedCensusFV2CompleteSelectionCost.completeSelection_bound
#print axioms ProjectedCensusFV2CompleteSelectionTransfer.comparison_input_bound
#print axioms ProjectedCensusFV2CompleteSelectionTransfer.inverseBudget_input_bound
#print axioms ProjectedCensusFV2CompleteSelectionTransfer.reciprocal_input_bound
#print axioms ProjectedCensusFV2CompleteSelectionTransfer.initialBudget_input_bound
#print axioms ProjectedCensusFV2CompleteSelectionTransfer.binaryInitial_input_bound
#print axioms ProjectedCensusFV2CompleteSelectionTransfer.completeSelection_input_bound
#print axioms ProjectedCensusFV2CompleteSelectionTransfer.completeSelection_polynomial_bound
