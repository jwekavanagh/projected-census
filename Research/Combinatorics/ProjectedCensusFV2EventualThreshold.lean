module
public import Research.Combinatorics.ProjectedCensusFV2Published

@[expose] public section
namespace ProjectedCensusFV2EventualThreshold
open ProjectedCensusFV2WireCodec ProjectedCensusFV2Transducer ProjectedCensusFV2Time
open ProjectedCensusFV2Envelope (serialize reply_roundtrip reply_count clock)
open ProjectedCensusFV2WireAPI (readReply Singleton)
open ProjectedCensusFV2Masks (SAT feasible)
open ProjectedCensusFV8G (Verifier)
open ProjectedCensusFV2Principal (ThresholdModel PaddedModel)
open ProjectedCensusFV2Logarithm (LogComparable threshold growth dominate)
open ProjectedCensusFV2Original (ValidWitness)
open ProjectedCensusFV2FirstWitness (resultCode)

open ProjectedCensusFV2Flip (HasComparator)
open ProjectedCensusFV2Logarithm (log)

def Hypothesis (a : ℕ) :=
  ∃ g : ℕ → ℕ, HasComparator g ∧ ∃ c : ℝ, 0 < c ∧
    ∃ N, ∀ n ≥ N, g n ≤ threshold c a n

theorem uniform {a : ℕ} (h : Hypothesis a) : ThresholdModel a := by
  obtain ⟨g,⟨q,k,C,M,t,u⟩,c,hc,N,v⟩ := h
  let B := (Finset.range N).sup g
  refine ⟨c+B,by positivity,q,k,C,M,t,?_⟩
  have le (n : ℕ) : g n ≤ threshold (c+B) a n := by
    have low := (ProjectedCensusFV2Logarithm.compare n).1
    have pos : 0 < log n := by linarith
    by_cases e : N ≤ n
    · exact (v n e).trans (Nat.ceil_mono (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (Nat.cast_nonneg B)) (by positivity)))
    have b : g n ≤ B := Finset.le_sup (f := g) (Finset.mem_range.mpr (by omega : n < N))
    apply b.trans
    apply Nat.cast_le (α := ℝ) |>.mp
    refine le_trans ?_ (Nat.le_ceil _)
    exact le_trans (le_add_of_nonneg_left hc.le)
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ low))
  intro xs hx
  exact u xs ((le _).trans hx)

theorem quantitative (a : ℕ) (ha : 1 ≤ a) (h : Hypothesis a ∨ PaddedModel a) :
    ∀ L, NP L → ∃ D C, 0 < C ∧ Within (fun n => 2^threshold C a n) D ∧ Decides D L :=
  ProjectedCensusFV2Principal.quantitative a ha (h.imp_left uniform)

theorem enumeration (a : ℕ) (ha : 1 ≤ a) (h : Hypothesis a ∨ PaddedModel a) :
    ProjectedCensusFV2Manuscript.Enumeration a :=
  ProjectedCensusFV2Manuscript.comparator ha (h.imp_left uniform)

end ProjectedCensusFV2EventualThreshold

#print axioms ProjectedCensusFV2EventualThreshold.Hypothesis
#print axioms ProjectedCensusFV2EventualThreshold.uniform
#print axioms ProjectedCensusFV2EventualThreshold.quantitative
#print axioms ProjectedCensusFV2EventualThreshold.enumeration
