import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

namespace Research.ProjectedCensus.Greedy

open Finset
open scoped BigOperators

abbrev Family := Finset (Finset ℕ)

/-- Every retained record has exactly D distinct labels, all below K. -/
def Valid (K D : ℕ) (F : Family) : Prop :=
  ∀ S ∈ F, S ⊆ range K ∧ S.card = D

def hits (F : Family) (a : ℕ) : ℕ := (F.filter (fun S => a ∈ S)).card

def dropHit (F : Family) (a : ℕ) : Family := F.filter (fun S => a ∉ S)

/-- Scan labels in increasing order, keeping the earlier maximum on ties. -/
def best (F : Family) : ℕ → ℕ
  | 0 => 0
  | k+1 =>
    let old := best F k
    if hits F old < hits F k then k else old

theorem best_lt (F : Family) (K : ℕ) (hK : 0 < K) : best F K < K := by
  induction K with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp [best]
    | succ k =>
      change (if hits F (best F (k + 1)) < hits F (k + 1)
        then k + 1 else best F (k + 1)) < (k + 1) + 1
      by_cases h : hits F (best F (k + 1)) < hits F (k + 1)
      · rw [if_pos h]
        exact Nat.lt_succ_self (k + 1)
      · rw [if_neg h]
        exact Nat.lt_trans (ih (by omega)) (Nat.lt_succ_self (k + 1))

theorem best_max (F : Family) (K a : ℕ) (ha : a < K) :
    hits F a ≤ hits F (best F K) := by
  induction K with
  | zero => omega
  | succ k ih =>
    by_cases h : hits F (best F k) < hits F k
    · simp only [best, if_pos h]
      by_cases e : a = k
      · simp [e]
      · exact (ih (by omega)).trans h.le
    · simp only [best, if_neg h]
      by_cases e : a = k
      · simpa [e] using (Nat.le_of_not_gt h)
      · exact ih (by omega)

theorem incidence_sum (K D : ℕ) (F : Family) (hF : Valid K D F) :
    (∑ a ∈ range K, hits F a) = F.card * D := by
  classical
  calc
    (∑ a ∈ range K, hits F a) =
        ∑ a ∈ range K, ∑ S ∈ F, if a ∈ S then (1 : ℕ) else 0 := by
      apply sum_congr rfl
      intro a _
      unfold hits
      rw [← Finset.sum_filter]
      simp
    _ = ∑ S ∈ F, ∑ a ∈ range K, if a ∈ S then (1 : ℕ) else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ S ∈ F, D := by
      apply sum_congr rfl
      intro S hS
      rw [← Finset.sum_filter]
      have he : (range K).filter (fun a => a ∈ S) = S := by
        ext a
        constructor
        · intro ha
          exact (mem_filter.mp ha).2
        · intro ha
          exact mem_filter.mpr ⟨(hF S hS).1 ha, ha⟩
      rw [he]
      simp [(hF S hS).2]
    _ = F.card * D := by simp [nsmul_eq_mul]

theorem greedy_incidence (K D : ℕ) (F : Family) (hF : Valid K D F) :
    F.card * D ≤ K * hits F (best F K) := by
  rw [← incidence_sum K D F hF]
  calc
    (∑ a ∈ range K, hits F a) ≤ ∑ _a ∈ range K, hits F (best F K) := by
      apply sum_le_sum
      intro a ha
      exact best_max F K a (mem_range.mp ha)
    _ = K * hits F (best F K) := by simp [nsmul_eq_mul]

theorem partition_count (F : Family) (a : ℕ) :
    hits F a + (dropHit F a).card = F.card := by
  exact Finset.card_filter_add_card_filter_not (fun S : Finset ℕ => a ∈ S)

def residual (K : ℕ) (F : Family) : ℕ → Family
  | 0 => F
  | n+1 =>
    let prev := residual K F n
    dropHit prev (best prev K)

def selected (K : ℕ) (F : Family) : ℕ → Finset ℕ
  | 0 => ∅
  | n+1 =>
    let prev := residual K F n
    let old := selected K F n
    if prev = ∅ then old else insert (best prev K) old

/-- R fuel is enough; the recurrence stops adding labels when the residual is empty. -/
def greedy (K : ℕ) (F : Family) : Finset ℕ := selected K F F.card

theorem residual_subset (K : ℕ) (F : Family) (n : ℕ) : residual K F n ⊆ F := by
  induction n with
  | zero => exact fun _ h => h
  | succ n ih =>
    intro S hS
    change S ∈ (residual K F n).filter (fun S => best (residual K F n) K ∉ S) at hS
    exact ih (mem_filter.mp hS).1

theorem residual_valid (K D : ℕ) (F : Family) (hF : Valid K D F) (n : ℕ) :
    Valid K D (residual K F n) := by
  intro S hS
  exact hF S (residual_subset K F n hS)

theorem selected_subset (K : ℕ) (F : Family) (hK : 0 < K) (n : ℕ) :
    selected K F n ⊆ range K := by
  induction n with
  | zero => simp [selected]
  | succ n ih =>
    simp only [selected]
    split
    · exact ih
    · intro a ha
      rcases mem_insert.mp ha with h | h
      · subst a
        exact mem_range.mpr (best_lt _ K hK)
      · exact ih h

theorem selected_card_le (K : ℕ) (F : Family) (n : ℕ) :
    (selected K F n).card ≤ n := by
  induction n with
  | zero => simp [selected]
  | succ n ih =>
    simp only [selected]
    split
    · omega
    · have h := card_insert_le (best (residual K F n) K) (selected K F n)
      omega

theorem mem_residual (K : ℕ) (F : Family) (n : ℕ) (S : Finset ℕ) :
    S ∈ residual K F n ↔ S ∈ F ∧ ∀ a ∈ selected K F n, a ∉ S := by
  induction n with
  | zero => simp [residual, selected]
  | succ n ih =>
    by_cases h : residual K F n = ∅
    · have hn : ¬ S ∈ residual K F n := by simp [h]
      have hn' : ¬ (S ∈ F ∧ ∀ a ∈ selected K F n, a ∉ S) := fun H => hn (ih.mpr H)
      simp [residual, dropHit, selected, h, hn']
    · simp only [residual, dropHit, mem_filter, selected, if_neg h, ih, mem_insert]
      constructor
      · rintro ⟨⟨hS, hold⟩, hnew⟩
        refine ⟨hS, ?_⟩
        intro a ha
        rcases ha with e | ha
        · simpa [e] using hnew
        · exact hold a ha
      · rintro ⟨hS, hall⟩
        exact ⟨⟨hS, fun a ha => hall a (Or.inr ha)⟩, hall _ (Or.inl rfl)⟩

theorem step_strict (K D : ℕ) (F : Family) (hF : Valid K D F)
    (hD : 0 < D) (hR : 0 < F.card) : (dropHit F (best F K)).card < F.card := by
  have h := greedy_incidence K D F hF
  have hp := partition_count F (best F K)
  have hpos : 0 < F.card * D := Nat.mul_pos hR hD
  have hh : 0 < hits F (best F K) := by
    by_contra hn
    have hz : hits F (best F K) = 0 := by omega
    rw [hz, Nat.mul_zero] at h
    omega
  omega

theorem residual_fuel (K D : ℕ) (F : Family) (hF : Valid K D F)
    (hD : 0 < D) (n : ℕ) : (residual K F n).card ≤ F.card - n := by
  induction n with
  | zero => simp [residual]
  | succ n ih =>
    by_cases h : residual K F n = ∅
    · simp [residual, dropHit, h]
    · have hp : 0 < (residual K F n).card := card_pos.mpr (nonempty_iff_ne_empty.mpr h)
      have hs := step_strict K D (residual K F n) (residual_valid K D F hF n) hD hp
      change (dropHit (residual K F n) (best (residual K F n) K)).card ≤ F.card - (n+1)
      omega

theorem residual_stable (K : ℕ) (F : Family) (n t : ℕ)
    (h : residual K F n = ∅) :
    residual K F (n+t) = ∅ ∧ selected K F (n+t) = selected K F n := by
  induction t with
  | zero => simpa using h
  | succ t ih =>
    rw [Nat.add_succ]
    simp [residual, selected, dropHit, ih.1, ih.2]

theorem greedy_hits (K D : ℕ) (F : Family) (hF : Valid K D F) (hD : 0 < D) :
    ∀ S ∈ F, ∃ a ∈ greedy K F, a ∈ S := by
  classical
  have hn := residual_fuel K D F hF hD F.card
  have he : residual K F F.card = ∅ := card_eq_zero.mp (by omega)
  intro S hS
  by_contra h
  have hh : ∀ a ∈ selected K F F.card, a ∉ S := by
    intro a ha hmem
    exact h ⟨a, ha, hmem⟩
  have hm := (mem_residual K F F.card S).mpr ⟨hS, hh⟩
  simp [he] at hm

theorem greedy_card_universe (K : ℕ) (F : Family) (hK : 0 < K) :
    (greedy K F).card ≤ K := by
  simpa [greedy] using card_le_card (selected_subset K F hK F.card)

theorem greedy_empty (K : ℕ) : greedy K (∅ : Family) = ∅ := by
  simp [greedy, selected]

/-- One actual greedy step has the required exponential decrease. -/
theorem step_exp (K D : ℕ) (F : Family) (hF : Valid K D F) (hK : 0 < K) :
    ((dropHit F (best F K)).card : ℝ) ≤ (F.card : ℝ) * Real.exp (-((D : ℝ)/K)) := by
  have hk : (0 : ℝ) < K := by exact_mod_cast hK
  have hs : (F.card : ℝ) * (D : ℝ) ≤ (K : ℝ) * (hits F (best F K) : ℝ) := by
    exact_mod_cast greedy_incidence K D F hF
  have hp : (hits F (best F K) : ℝ) + ((dropHit F (best F K)).card : ℝ) = (F.card : ℝ) := by
    exact_mod_cast partition_count F (best F K)
  have hd : (F.card : ℝ) * ((D : ℝ)/K) ≤ (hits F (best F K) : ℝ) := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hk).2
    simpa [mul_comm] using hs
  calc
    ((dropHit F (best F K)).card : ℝ) ≤ (F.card : ℝ) * (1 - (D : ℝ)/K) := by
      rw [mul_sub, mul_one]
      linarith
    _ ≤ (F.card : ℝ) * Real.exp (-((D : ℝ)/K)) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      linarith [Real.add_one_le_exp (-((D : ℝ)/K))]

theorem residual_exp (K D : ℕ) (F : Family) (hF : Valid K D F) (hK : 0 < K) (n : ℕ) :
    ((residual K F n).card : ℝ) ≤ (F.card : ℝ) * Real.exp (-(n : ℝ) * ((D : ℝ)/K)) := by
  induction n with
  | zero => simp [residual]
  | succ n ih =>
    change ((dropHit (residual K F n) (best (residual K F n) K)).card : ℝ) ≤ _
    calc
      _ ≤ ((residual K F n).card : ℝ) * Real.exp (-((D : ℝ)/K)) :=
        step_exp K D _ (residual_valid K D F hF n) hK
      _ ≤ ((F.card : ℝ) * Real.exp (-(n : ℝ) * ((D : ℝ)/K))) * Real.exp (-((D : ℝ)/K)) :=
        mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le
      _ = _ := by
        rw [mul_assoc, ← Real.exp_add]
        have he : -(n : ℝ) * ((D : ℝ)/K) + -((D : ℝ)/K) =
            -((n+1 : ℕ) : ℝ) * ((D : ℝ)/K) := by push_cast; ring
        rw [he]

/-- The actual executable greedy output meets the ceiling bound. -/
theorem greedy_card_log (K D : ℕ) (F : Family) (hF : Valid K D F)
    (hK : 0 < K) (hD : 0 < D) (hR : 0 < F.card) :
    (greedy K F).card ≤ Nat.ceil ((K : ℝ)/D * (Real.log (F.card : ℝ) + 1)) := by
  let R : ℝ := F.card
  let j : ℕ := Nat.ceil ((K : ℝ)/D * (Real.log R + 1))
  have hk : (0 : ℝ) < K := by exact_mod_cast hK
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  have hr : 0 < R := by dsimp [R]; exact_mod_cast hR
  have hj : (K : ℝ)/D * (Real.log R + 1) ≤ (j : ℝ) := Nat.le_ceil _
  have hx : 0 < (D : ℝ)/K := div_pos hd hk
  have heq : ((K : ℝ)/D * (Real.log R + 1)) * ((D : ℝ)/K) = Real.log R + 1 := by
    field_simp [ne_of_gt hk, ne_of_gt hd] <;> ring
  have hj' := mul_le_mul_of_nonneg_right hj hx.le
  rw [heq] at hj'
  have hb := residual_exp K D F hF hK j
  change ((residual K F j).card : ℝ) ≤ R * Real.exp (-(j : ℝ) * ((D : ℝ)/K)) at hb
  have hsmall : R * Real.exp (-(j : ℝ) * ((D : ℝ)/K)) < 1 := by
    calc
      _ ≤ R * Real.exp (-(Real.log R + 1)) := by
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hr.le
        linarith
      _ = Real.exp (Real.log R) * Real.exp (-(Real.log R + 1)) := by
        rw [Real.exp_log hr]
      _ = Real.exp (-1) := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hzero : (residual K F j).card = 0 := by
    have hlt : ((residual K F j).card : ℝ) < 1 := hb.trans_lt hsmall
    have hn : (residual K F j).card < 1 := by exact_mod_cast hlt
    omega
  have hempty := card_eq_zero.mp hzero
  change (selected K F F.card).card ≤ j
  by_cases h : F.card ≤ j
  · exact (selected_card_le K F F.card).trans h
  · have hjle : j ≤ F.card := by omega
    have hs := (residual_stable K F j (F.card-j) hempty).2
    have hsum : j + (F.card-j) = F.card := by omega
    rw [hsum] at hs
    rw [hs]
    exact selected_card_le K F j

/-- A uniform record cap R ≥ 1 yields the normalized aggregate census inequality. -/
theorem aggregate_bound (q K D R : ℕ) (families : ℕ → Family)
    (hK : 0 < K) (hD : 0 < D) (hR : 0 < R)
    (hv : ∀ i < q, Valid K D (families i))
    (hc : ∀ i < q, (families i).card ≤ R) :
    (∑ i ∈ range q, ((greedy K (families i)).card : ℝ)) / (K : ℝ) ≤
      (q : ℝ)/D * (Real.log (R : ℝ) + 1) + (q : ℝ)/K := by
  have hk : (0 : ℝ) < K := by exact_mod_cast hK
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  have hr : (0 : ℝ) < R := by exact_mod_cast hR
  have hr1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hl : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg hr1
  have hcap : 0 ≤ (K : ℝ)/D * (Real.log (R : ℝ) + 1) :=
    mul_nonneg (div_pos hk hd).le (by linarith)
  have hi : ∀ i < q, ((greedy K (families i)).card : ℝ) ≤
      (K : ℝ)/D * (Real.log (R : ℝ) + 1) + 1 := by
    intro i hi
    by_cases he : families i = ∅
    · rw [he, greedy_empty, card_empty, Nat.cast_zero]
      linarith
    · have hp : 0 < (families i).card := card_pos.mpr (nonempty_iff_ne_empty.mpr he)
      have hb := greedy_card_log K D (families i) (hv i hi) hK hD hp
      have hpos : (0 : ℝ) < (families i).card := by exact_mod_cast hp
      have hle : ((families i).card : ℝ) ≤ R := by exact_mod_cast hc i hi
      have hlog := Real.log_le_log hpos hle
      have hm : (K : ℝ)/D * (Real.log ((families i).card : ℝ) + 1) ≤
          (K : ℝ)/D * (Real.log (R : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (div_pos hk hd).le
      have hb' := hb.trans (Nat.ceil_mono hm)
      have hcast : ((greedy K (families i)).card : ℝ) ≤
          (Nat.ceil ((K : ℝ)/D * (Real.log (R : ℝ) + 1)) : ℝ) := by exact_mod_cast hb'
      exact hcast.trans (Nat.ceil_lt_add_one hcap).le
  have hsum : (∑ i ∈ range q, ((greedy K (families i)).card : ℝ)) ≤
      (q : ℝ) * ((K : ℝ)/D * (Real.log (R : ℝ) + 1) + 1) := by
    calc
      _ ≤ ∑ _i ∈ range q, ((K : ℝ)/D * (Real.log (R : ℝ) + 1) + 1) := by
        apply sum_le_sum
        intro i hm
        exact hi i (mem_range.mp hm)
      _ = _ := by simp [nsmul_eq_mul] <;> ring
  calc
    _ ≤ (q : ℝ) * ((K : ℝ)/D * (Real.log (R : ℝ) + 1) + 1) / K :=
      div_le_div_of_nonneg_right hsum hk.le
    _ = _ := by field_simp [ne_of_gt hk, ne_of_gt hd] <;> ring

end Research.ProjectedCensus.Greedy

#print axioms Research.ProjectedCensus.Greedy.best_lt
#print axioms Research.ProjectedCensus.Greedy.best_max
#print axioms Research.ProjectedCensus.Greedy.incidence_sum
#print axioms Research.ProjectedCensus.Greedy.greedy_incidence
#print axioms Research.ProjectedCensus.Greedy.partition_count
#print axioms Research.ProjectedCensus.Greedy.residual_subset
#print axioms Research.ProjectedCensus.Greedy.residual_valid
#print axioms Research.ProjectedCensus.Greedy.selected_subset
#print axioms Research.ProjectedCensus.Greedy.selected_card_le
#print axioms Research.ProjectedCensus.Greedy.mem_residual
#print axioms Research.ProjectedCensus.Greedy.step_strict
#print axioms Research.ProjectedCensus.Greedy.residual_fuel
#print axioms Research.ProjectedCensus.Greedy.residual_stable
#print axioms Research.ProjectedCensus.Greedy.greedy_hits
#print axioms Research.ProjectedCensus.Greedy.greedy_card_universe
#print axioms Research.ProjectedCensus.Greedy.greedy_empty
#print axioms Research.ProjectedCensus.Greedy.step_exp
#print axioms Research.ProjectedCensus.Greedy.residual_exp
#print axioms Research.ProjectedCensus.Greedy.greedy_card_log
#print axioms Research.ProjectedCensus.Greedy.aggregate_bound
