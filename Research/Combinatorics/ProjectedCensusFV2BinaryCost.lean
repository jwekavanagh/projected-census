import Research.Combinatorics.ProjectedCensusFV2Shift
import Research.Combinatorics.ProjectedCensusFV2Uniform
import Research.Combinatorics.ProjectedCensusFV2ConvolutionCost
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Log

set_option autoImplicit false

namespace ProjectedCensusFV2BinaryCost

open ProjectedCensusFV2Search ProjectedCensusFV2Hash

/-- Materialized coordinates of the existing quotient representation. -/
def encode {b : Nat} (x : Bits b) : Vector (ZMod 2) b :=
  Vector.ofFn x

def decode {b : Nat} (x : Vector (ZMod 2) b) : Bits b :=
  fun i => x[i.val]

theorem decode_encode {b : Nat} (x : Bits b) :
    decode (encode x) = x := by
  funext i
  simp [decode, encode]

theorem encode_length {b : Nat} (x : Bits b) :
    (encode x).toArray.size = b := by
  simp

theorem encode_injective (b : Nat) :
    Function.Injective (@encode b) := by
  intro x y h
  have e := congrArg (@decode b) h
  simpa only [decode_encode] using e

/-- The materialization is exactly the canonical cache. -/
theorem cache_correspondence {b : Nat} (x : Bits b) :
    decode (encode x) =
      ProjectedCensusFV2Shift.cache x := by
  rw [decode_encode, ProjectedCensusFV2Shift.cache_eq]

def encodedAdd {b : Nat}
    (x y : Vector (ZMod 2) b) : Vector (ZMod 2) b :=
  encode (decode x + decode y)

def encodedShift {b : Nat}
    (z x : Vector (ZMod 2) b) : Vector (ZMod 2) b :=
  encode (ProjectedCensusFV2Shift.shift (decode z) (decode x))

def encodedMul {b : Nat}
    (z x y : Vector (ZMod 2) b) : Vector (ZMod 2) b :=
  encode (ProjectedCensusFV2Shift.mul
    (decode z) (decode x) (decode y))

theorem addition_correspondence {b : Nat}
    (x y : Bits b) :
    decode (encodedAdd (encode x) (encode y)) = x + y := by
  simp only [encodedAdd, decode_encode]

theorem shift_correspondence {b : Nat}
    (z x : Bits b) :
    decode (encodedShift (encode z) (encode x)) =
      ProjectedCensusFV2Shift.shift z x := by
  simp only [encodedShift, decode_encode]

theorem multiplication_correspondence {b : Nat}
    (z x y : Bits b) :
    decode (encodedMul (encode z) (encode x) (encode y)) =
      ProjectedCensusFV2Shift.mul z x y := by
  simp only [encodedMul, decode_encode]

theorem multiplication_correct {b : Nat}
    (hb : 0 < b) (z x y : Bits b) :
    ProjectedCensusFV2Shift.value z
      (decode (encodedMul (encode z) (encode x) (encode y))) =
      ProjectedCensusFV2Shift.value z x *
        ProjectedCensusFV2Shift.value z y := by
  rw [multiplication_correspondence]
  exact ProjectedCensusFV2Shift.value_mul hb z x y

theorem addition_width {b : Nat}
    (x y : Vector (ZMod 2) b) :
    (encodedAdd x y).toArray.size = b := by
  simp

theorem shift_width {b : Nat}
    (z x : Vector (ZMod 2) b) :
    (encodedShift z x).toArray.size = b := by
  simp

theorem multiplication_width {b : Nat}
    (z x y : Vector (ZMod 2) b) :
    (encodedMul z x y).toArray.size = b := by
  simp

/-- Explicit relative coefficient storage, in binary coordinates.
    This counts logical binary cells, not allocated machine bytes. -/
def coefficientCells (b D : Nat) : Nat :=
  b * (D + 1)

def recurrenceCells (b D : Nat) : Nat :=
  2 * coefficientCells b D

theorem coefficientCells_bound (b D : Nat) (h : 1 <= D) :
    coefficientCells b D <= 2*b*D := by
  unfold coefficientCells
  nlinarith

theorem recurrenceCells_bound (b D : Nat) (h : 1 <= D) :
    recurrenceCells b D <= 4*b*D := by
  unfold recurrenceCells
  calc
    2 * coefficientCells b D <= 2 * (2*b*D) :=
      Nat.mul_le_mul_left 2 (coefficientCells_bound b D h)
    _ = 4*b*D := by ring

end ProjectedCensusFV2BinaryCost

namespace ProjectedCensusFV2InputCost

def inputLength (s : List Bool) : Nat := s.length

def constructionBudget (s : List Bool) : Nat :=
  ProjectedCensusFV2Original.budget s

def towerDepth (s : List Bool) : Nat :=
  Nat.clog 2 (constructionBudget s)

def extensionDegree (s : List Bool) : Nat :=
  2^(towerDepth s)

def baseWidth (s : List Bool) : Nat :=
  ProjectedCensusFV2Uniform.size (constructionBudget s)

theorem budget_exact (s : List Bool) :
    constructionBudget s = 4*inputLength s+1 := by
  rfl

theorem width_exact (s : List Bool) :
    baseWidth s = 4+2*towerDepth s := by
  unfold baseWidth ProjectedCensusFV2Uniform.size towerDepth
  omega

theorem cardinality_exact (s : List Bool) :
    2^(baseWidth s) = 16*(extensionDegree s)^2 := by
  rw [width_exact]
  unfold extensionDegree
  rw [pow_add, Nat.mul_comm 2 (towerDepth s), pow_mul]
  rfl

/-- The arithmetic transfer is separated from the ceiling-log lemma
    so the remaining hypothesis is visible in the theorem type. -/
theorem arithmetic_transfer (N D : Nat)
    (h : D <= 2*(4*N+1)) :
    44*D^2 <= 176*(4*N+1)^2 := by
  have hs := Nat.mul_le_mul h h
  nlinarith

theorem cardinality_transfer (N D q : Nat)
    (h : D <= 2*(4*N+1))
    (hq : q = 16*D^2) :
    q <= 64*(4*N+1)^2 := by
  subst q
  have hs := Nat.mul_le_mul h h
  nlinarith

theorem counted_construction_transfer
    {F : Type} [Field F]
    (a : F) (s : List Bool)
    (h : extensionDegree s <= 2*(4*inputLength s+1)) :
    (ProjectedCensusFV2ConstructionCost.countedCoefficients
      a (towerDepth s)).2 <=
        176*(4*inputLength s+1)^2 := by
  apply le_trans
    (ProjectedCensusFV2QuadraticCost.countedCoefficients_quadratic
      a (towerDepth s))
  exact arithmetic_transfer (inputLength s) (extensionDegree s) h

end ProjectedCensusFV2InputCost
#print axioms ProjectedCensusFV2BinaryCost.decode_encode
#print axioms ProjectedCensusFV2BinaryCost.encode_length
#print axioms ProjectedCensusFV2BinaryCost.encode_injective
#print axioms ProjectedCensusFV2BinaryCost.cache_correspondence
#print axioms ProjectedCensusFV2BinaryCost.addition_correspondence
#print axioms ProjectedCensusFV2BinaryCost.shift_correspondence
#print axioms ProjectedCensusFV2BinaryCost.multiplication_correspondence
#print axioms ProjectedCensusFV2BinaryCost.multiplication_correct
#print axioms ProjectedCensusFV2BinaryCost.addition_width
#print axioms ProjectedCensusFV2BinaryCost.shift_width
#print axioms ProjectedCensusFV2BinaryCost.multiplication_width
#print axioms ProjectedCensusFV2BinaryCost.coefficientCells_bound
#print axioms ProjectedCensusFV2BinaryCost.recurrenceCells_bound
#print axioms ProjectedCensusFV2InputCost.budget_exact
#print axioms ProjectedCensusFV2InputCost.width_exact
#print axioms ProjectedCensusFV2InputCost.cardinality_exact
#print axioms ProjectedCensusFV2InputCost.arithmetic_transfer
#print axioms ProjectedCensusFV2InputCost.cardinality_transfer
#print axioms ProjectedCensusFV2InputCost.counted_construction_transfer


namespace ProjectedCensusFV2InputCost

theorem constructionBudget_positive (s : List Bool) :
    0 < constructionBudget s := by
  rw [budget_exact]
  omega

theorem extensionDegree_lower (s : List Bool) :
    constructionBudget s <= extensionDegree s := by
  unfold extensionDegree towerDepth
  exact Nat.le_pow_clog (by decide) _

theorem extensionDegree_upper (s : List Bool) :
    extensionDegree s < 2 * constructionBudget s := by
  unfold extensionDegree towerDepth
  have hp := constructionBudget_positive s
  by_cases h : constructionBudget s <= 1
  · rw [Nat.clog_of_right_le_one h]
    simp
    omega
  · have hm : 1 < constructionBudget s := by omega
    have hr : 0 < Nat.clog 2 (constructionBudget s) :=
      Nat.clog_pos (by decide) hm
    have hpred :
        2 ^ (Nat.clog 2 (constructionBudget s) - 1) <
          constructionBudget s := by
      simpa only [Nat.pred_eq_sub_one] using
        (Nat.pow_pred_clog_lt_self 2 hm)
    have he :
        Nat.clog 2 (constructionBudget s) =
          Nat.clog 2 (constructionBudget s) - 1 + 1 := by
      omega
    calc
      2 ^ Nat.clog 2 (constructionBudget s) =
          2 ^ (Nat.clog 2 (constructionBudget s) - 1) * 2 := by
        conv_lhs => rw [he, pow_succ]
      _ < 2 * constructionBudget s := by
        omega

theorem extensionDegree_input_bound (s : List Bool) :
    extensionDegree s <= 2*(4*inputLength s+1) := by
  have h := extensionDegree_upper s
  rw [budget_exact] at h
  omega

theorem baseCardinality_input_bound (s : List Bool) :
    2^(baseWidth s) <= 64*(4*inputLength s+1)^2 := by
  exact cardinality_transfer
    (inputLength s)
    (extensionDegree s)
    (2^(baseWidth s))
    (extensionDegree_input_bound s)
    (cardinality_exact s)

theorem counted_construction_unconditional
    {F : Type} [Field F]
    (a : F) (s : List Bool) :
    (ProjectedCensusFV2ConstructionCost.countedCoefficients
      a (towerDepth s)).2 <=
        176*(4*inputLength s+1)^2 := by
  exact counted_construction_transfer
    a s (extensionDegree_input_bound s)

end ProjectedCensusFV2InputCost

#print axioms ProjectedCensusFV2InputCost.constructionBudget_positive
#print axioms ProjectedCensusFV2InputCost.extensionDegree_lower
#print axioms ProjectedCensusFV2InputCost.extensionDegree_upper
#print axioms ProjectedCensusFV2InputCost.extensionDegree_input_bound
#print axioms ProjectedCensusFV2InputCost.baseCardinality_input_bound
#print axioms ProjectedCensusFV2InputCost.counted_construction_unconditional
