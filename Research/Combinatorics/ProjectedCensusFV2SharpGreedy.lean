module
public import Research.Combinatorics.ProjectedCensusFV8G
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-! Section 4. The list of records is indexed by occurrences, including duplicates. -/
@[expose] public section
namespace ProjectedCensusFV2SharpGreedy
open ProjectedCensusFV8B ProjectedCensusFV8G

variable {R K D : ℕ} (a : Fin R → Fin K → Bool) (d : Fin K) (S : Finset (Fin R))

theorem stable (t : ℕ) (h : remaining a d S t = ∅) (n : ℕ) :
    remaining a d S (t+n) = ∅ ∧ chosen a d S (t+n) = chosen a d S t := by
  induction n with
  | zero => exact ⟨h,rfl⟩
  | succ n ih =>
    rw [← Nat.add_assoc,remaining,chosen]
    simp [ih.1,ih.2,removeHits]

theorem decay (hd : D ≤ K)
    (row : ∀ i, (∑ j : Fin K, if a i j = true then 1 else 0) = D) (n : ℕ) :
    ((remaining a d S n).card : ℝ) ≤ S.card * Real.exp (-(n : ℝ) * ((D : ℝ)/K)) := by
  have pos : 0 < K := Nat.zero_lt_of_lt d.isLt
  have hk : (0 : ℝ) < K := by exact_mod_cast pos
  induction n with
  | zero => simp [remaining]
  | succ n ih =>
    have step := remaining_step a d S hd row n
    have le : (K : ℝ) * (remaining a d S (n+1)).card ≤
        ((K : ℝ)-D) * (remaining a d S n).card := by
      rw [← Nat.cast_sub hd]
      exact_mod_cast step
    have lin : (1 : ℝ) - D/(K : ℝ) ≤ Real.exp (-(D/(K : ℝ))) := by
      linarith [Real.add_one_le_exp (-(D/(K : ℝ)))]
    calc
      _ ≤ ((remaining a d S n).card : ℝ) * (1 - D/(K : ℝ)) := by
        field_simp
        nlinarith
      _ ≤ ((remaining a d S n).card : ℝ) * Real.exp (-(D/(K : ℝ))) :=
        mul_le_mul_of_nonneg_left lin (by positivity)
      _ ≤ S.card * Real.exp (-(n : ℝ) * ((D : ℝ)/K)) * Real.exp (-(D/(K : ℝ))) :=
        mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le
      _ = _ := by rw [mul_assoc,← Real.exp_add,Nat.cast_succ]; congr 2; ring

theorem sharp (hD : 0 < D) (hd : D ≤ K)
    (row : ∀ i, (∑ j : Fin K, if a i j = true then 1 else 0) = D)
    (hS : 0 < S.card) (fuel : ℕ) :
    (chosen a d S fuel).card ≤ Nat.ceil ((K : ℝ)/D * (Real.log (S.card : ℝ) + 1)) := by
  let t := Nat.ceil ((K : ℝ)/D * (Real.log (S.card : ℝ) + 1))
  have hk : (0 : ℝ) < K := by exact_mod_cast (hD.trans_le hd)
  have hp : (0 : ℝ) < D := by exact_mod_cast hD
  have hs : (0 : ℝ) < S.card := by exact_mod_cast hS
  have ht : (K : ℝ)/D * (Real.log (S.card : ℝ) + 1) ≤ (t : ℝ) := Nat.le_ceil _
  have mul := mul_le_mul_of_nonneg_right ht (div_pos hp hk).le
  rw [show (K : ℝ)/D * (Real.log (S.card : ℝ) + 1) * (D/(K : ℝ)) =
    Real.log (S.card : ℝ) + 1 by field_simp] at mul
  have empty : remaining a d S t = ∅ := by
    have small : ((remaining a d S t).card : ℝ) < 1 := by
      apply (decay a d S hd row t).trans_lt
      calc
        _ = Real.exp (Real.log (S.card : ℝ) + -(t : ℝ) * (D/(K : ℝ))) := by
          rw [Real.exp_add,Real.exp_log hs]
        _ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have h : (remaining a d S t).card < 1 := by exact_mod_cast small
    exact Finset.card_eq_zero.mp (by omega)
  by_cases h : fuel ≤ t
  · exact (chosen_card_le a d S _).trans h
  have e := (stable a d S t empty (fuel-t)).2
  rw [Nat.add_sub_of_le (by omega : t ≤ fuel)] at e
  rw [e]
  exact chosen_card_le _ _ _ _

theorem record_cap (K D : ℕ) (rs : List (Finset ℕ)) (hk : 0 < K)
    (hD : 0 < D) (hd : D ≤ K) (hr : 0 < rs.length)
    (h : ∀ T ∈ rs, T.card = D ∧ ∀ y ∈ T, y < K) :
    (selectRecords K D rs).card ≤ Nat.ceil ((K : ℝ)/D * (Real.log (rs.length : ℝ) + 1)) := by
  simp only [selectRecords,hk,↓reduceDIte,Finset.card_map]
  simpa only [Finset.card_univ,Fintype.card_fin] using
    sharp (incidence K rs) ⟨0,hk⟩ Finset.univ hD hd (incidence_row K D rs h)
      (by simpa using hr) (roundBudget K D rs.length)

end ProjectedCensusFV2SharpGreedy

#print axioms ProjectedCensusFV2SharpGreedy.stable
#print axioms ProjectedCensusFV2SharpGreedy.decay
#print axioms ProjectedCensusFV2SharpGreedy.sharp
#print axioms ProjectedCensusFV2SharpGreedy.record_cap
