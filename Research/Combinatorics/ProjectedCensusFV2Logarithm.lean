module
public import Research.Combinatorics.ProjectedCensusFV2Flip
public import Research.Combinatorics.ProjectedCensusFV2Assembly
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Exact base-two real thresholds in Definition 2.2 and their connection
to the integer clock used by the algorithms. -/
@[expose] public section
namespace ProjectedCensusFV2Logarithm
open ProjectedCensusFV2Envelope ProjectedCensusFV2Time ProjectedCensusFV2Flip

noncomputable def log (n : ℕ) := Real.logb 2 ((n : ℝ)+2)
noncomputable def threshold (c : ℝ) (a n : ℕ) := Nat.ceil (c*log n^a)

theorem compare (n : ℕ) : 1 ≤ log n ∧ log n ≤ bits n ∧ (bits n : ℝ) ≤ 2*log n := by
  have two : (1 : ℝ) < 2 := by norm_num
  have lo := Real.logb_le_logb_of_le two (show (0 : ℝ) < 2 by norm_num)
    (show (2 : ℝ) ≤ n+2 by simp)
  rw [Real.logb_self_eq_one two] at lo
  have upper : (n : ℝ)+2 ≤ 2^bits n := by
    exact_mod_cast (Nat.lt_log2_self (n := n+2)).le
  have lower : (2 : ℝ)^(n+2).log2 ≤ (n : ℝ)+2 := by
    exact_mod_cast Nat.log2_self_le (n := n+2) (by omega)
  have u := Real.logb_le_logb_of_le two (by positivity) upper
  have l := Real.logb_le_logb_of_le two (by positivity) lower
  rw [Real.logb_pow,Real.logb_self_eq_one two,mul_one] at u l
  refine ⟨lo,u,?_⟩
  unfold bits log
  rw [Nat.cast_succ]
  linarith

theorem positive (c : ℝ) (hc : 0 < c) (a n : ℕ) : 1 ≤ threshold c a n :=
  Nat.one_le_ceil_iff.mpr (mul_pos hc (pow_pos (lt_of_lt_of_le zero_lt_one (compare n).1) _))

theorem growth (c : ℝ) (hc : 0 < c) (a n : ℕ) :
    threshold c a n ≤ Nat.ceil c * bits n^a := by
  apply Nat.ceil_le.mpr
  rw [Nat.cast_mul,Nat.cast_pow]
  have h := (compare n).2.1
  have h' := Nat.le_ceil c
  have h0 : 0 ≤ log n := zero_le_one.trans (compare n).1
  gcongr

theorem dominate (A a n : ℕ) :
    A * bits n^a ≤ threshold ((A:ℝ)*2^a+1) a n := by
  have h := (compare n).2.2
  have h0 : 0 ≤ log n := zero_le_one.trans (compare n).1
  apply Nat.cast_le (α := ℝ) |>.mp
  apply le_trans _ (Nat.le_ceil _)
  rw [Nat.cast_mul,Nat.cast_pow,add_mul,one_mul,mul_assoc,← mul_pow]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h a)
    (Nat.cast_nonneg A)).trans (le_add_of_nonneg_right (by positivity))

theorem clock_iff (a : ℕ) (f : FunctionOnBits) :
    Time a f ↔ ∃ c : ℝ, 0 < c ∧ Within (fun n => 2^threshold c a n) f := by
  constructor
  · rintro ⟨A,h⟩
    exact ⟨(A:ℝ)*2^a+1,by positivity,enlarge _ _ _ h (fun n =>
      Nat.pow_le_pow_right (by decide) (dominate A a n))⟩
  · rintro ⟨c,hc,h⟩
    exact ⟨Nat.ceil c,enlarge _ _ _ h (fun n =>
      Nat.pow_le_pow_right (by decide) (growth c hc a n))⟩

def LogComparable := ∃ c : ℝ, 0 < c ∧ HasComparator (threshold c 1)

theorem forward (eq : P = NP) : LogComparable :=
  ⟨1,zero_lt_one,principal eq _ (positive 1 zero_lt_one 1)⟩

theorem charges (a : ℕ) (ha : 1 ≤ a) (c : ℝ) (hc : 0 < c)
    (h : HasComparator (threshold c a)) :
    ∃ q k C, ∃ M : ProjectedCensusFV2Transducer.Table q k,
      ProjectedCensusFV2TupleClock.Costed M C ∧
      ProjectedCensusFV2Assembly.Combined M a C
        (ProjectedCensusFV2Plan.thresholdPlan (Nat.ceil c) a) := by
  obtain ⟨q,k,C,M,hm,ok⟩ := h
  exact ⟨q,k,C,M,hm,ProjectedCensusFV2Assembly.threshold M _ _ _ _ ha hm (growth c hc a) ok⟩

end ProjectedCensusFV2Logarithm

#print axioms ProjectedCensusFV2Logarithm.log
#print axioms ProjectedCensusFV2Logarithm.threshold
#print axioms ProjectedCensusFV2Logarithm.compare
#print axioms ProjectedCensusFV2Logarithm.positive
#print axioms ProjectedCensusFV2Logarithm.growth
#print axioms ProjectedCensusFV2Logarithm.dominate
#print axioms ProjectedCensusFV2Logarithm.clock_iff
#print axioms ProjectedCensusFV2Logarithm.LogComparable
#print axioms ProjectedCensusFV2Logarithm.forward
#print axioms ProjectedCensusFV2Logarithm.charges
