module
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! Candidate numerical core of Lemma 5.1. Counting ordered pairs for the
explicit finite-field family is not assumed to be certified here. -/
@[expose] public section
namespace ProjectedCensusFV2D
open scoped BigOperators

theorem collision_gap (K M : ℚ) (hK : 2 ≤ K) (hM : 2*K^2 ≤ M) :
    1/K + 1/(4*K^2) + 1/M < 1/(K-1) := by
  have hK0 : 0 < K := by linarith
  have hKm : 0 < K-1 := by linarith
  have hP : 0 < 2*K^2 := by positivity
  have hM0 : 0 < M := lt_of_lt_of_le hP hM
  have hdiv : 1/M ≤ 1/(2*K^2) := one_div_le_one_div_of_le hP hM
  have he : 1/(K-1) - (1/K+1/(4*K^2)+1/(2*K^2)) = (K+3)/(4*K^2*(K-1)) := by
    field_simp [ne_of_gt hK0,ne_of_gt hKm] <;> ring
  have hpos : 0 < (K+3)/(4*K^2*(K-1)) := by positivity
  linarith

-- A proof of the finite Cauchy-Schwarz estimate for an indexed collection
-- of bin counts. Derivation via nonnegative squared deviations avoids
-- requiring a particular library Cauchy-Schwarz theorem name.
theorem bin_second_moment {ι : Type*} (S : Finset ι) (c : ι → ℚ) :
    (∑ i ∈ S, c i)^2 ≤ (S.card : ℚ) * ∑ i ∈ S, (c i)^2 := by
  let M := ∑ i ∈ S, c i
  let N := (S.card : ℚ)
  by_cases hN : N=0
  · have hz : S.card=0 := by
      change (S.card : ℚ) = 0 at hN
      exact_mod_cast hN
    have he := Finset.card_eq_zero.mp hz
    simp [he]
  · have hpos : 0 < N := lt_of_le_of_ne (by dsimp [N]; positivity) (Ne.symm hN)
    let a := M/N
    have hs : 0 ≤ ∑ i ∈ S, (c i-a)^2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have he : (∑ i ∈ S, (c i-a)^2) = (∑ i ∈ S, (c i)^2) - 2*a*M + N*a^2 := by
      calc
        _ = ∑ i ∈ S, ((c i)^2 - (2*a)*c i + a^2) := by
          apply Finset.sum_congr rfl
          intro i hi; ring
        _ = _ := by
          simp [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,M,N,nsmul_eq_mul] <;> ring
    rw [he] at hs
    have ha : N*a=M := by dsimp [a]; field_simp [hN]
    have hmul := mul_nonneg (le_of_lt hpos) hs
    rw [← ha] at hmul
    calc
      M^2 = (N*a)^2 := by rw [ha]
      _ ≤ N * ∑ i ∈ S, (c i)^2 := by nlinarith

-- If every processed map had large normalized collision cost, its sum
-- would also be large. Strict mean gap forces a low-cost map.
theorem exists_below_average_bound {ι : Type*} (S : Finset ι) (c : ι → ℚ) (b : ℚ)
    (h : ∑ i ∈ S, c i < (S.card : ℚ)*b) : ∃ i ∈ S, c i < b := by
  by_contra hn
  push_neg at hn
  have hl : (∑ _i ∈ S, b) ≤ ∑ i ∈ S, c i := Finset.sum_le_sum hn
  have he : (∑ _i ∈ S, b) = (S.card : ℚ)*b := by simp [nsmul_eq_mul]
  rw [he] at hl
  exact (not_lt_of_ge hl) h

end ProjectedCensusFV2D
#print axioms ProjectedCensusFV2D.collision_gap
#print axioms ProjectedCensusFV2D.bin_second_moment
#print axioms ProjectedCensusFV2D.exists_below_average_bound
