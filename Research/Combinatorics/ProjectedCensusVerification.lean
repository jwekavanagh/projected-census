import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

namespace Research.ProjectedCensus.Verification

/-- The analytic fallback inequality, with normalized selected count `c`,
normalized additive error `err`, and `l = ln R` in the application.
This proves the numerical implication only, not the greedy or time semantics. -/
theorem fallback_log_bound (m s c err l : ℝ)
    (hs : 0 < s) (hm : m ≤ s) (hf : 1 / 2 < c)
    (he : err ≤ 1 / 4) (hg : c ≤ 16 / s * (l + 1) + err) :
    m < 64 * (l + 1) := by
  have h : (1 : ℝ) / 4 < 16 / s * (l + 1) := by linarith
  have h' : (1 : ℝ) / 4 < (16 * (l + 1)) / s := by
    calc
      (1 : ℝ) / 4 < 16 / s * (l + 1) := h
      _ = (16 * (l + 1)) / s := by ring
  have h'' := (lt_div_iff₀ hs).mp h'
  linarith

/-- Any alphabet of at least three patterns has a common legal missing
pattern for two worlds, even if their true patterns differ. -/
theorem common_missing_pattern (J a b : ℕ) (hJ : 3 ≤ J) :
    ∃ c : ℕ, c < J ∧ c ≠ a ∧ c ≠ b := by
  by_cases h0 : a = 0 ∨ b = 0
  · by_cases h1 : a = 1 ∨ b = 1
    · exact ⟨2, by omega, by omega, by omega⟩
    · exact ⟨1, by omega, by omega, by omega⟩
  · exact ⟨0, by omega, by omega, by omega⟩

end Research.ProjectedCensus.Verification

#print axioms Research.ProjectedCensus.Verification.fallback_log_bound
#print axioms Research.ProjectedCensus.Verification.common_missing_pattern
