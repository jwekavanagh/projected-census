module
public import Research.Combinatorics.ProjectedCensusFV2Fallback

@[expose] public section
namespace ProjectedCensusFV2Fraction
open ProjectedCensusFV8 ProjectedCensusFV8B ProjectedCensusFV8C ProjectedCensusFV8D
open ProjectedCensusFV8E ProjectedCensusFV8F ProjectedCensusFV8G
open ProjectedCensusFV2Envelope ProjectedCensusFV2Original ProjectedCensusFV2Inverse
open ProjectedCensusFV2Uniform ProjectedCensusFV2Bounded

open ProjectedCensusFV2Fallback (dataFor family_bound row_size census_bounds ReplyBound record_limit)

theorem arithmetic {s K C h : ℕ} (hd : s^3 ≤ K)
    (le : C ≤ 16*s^2*((K/s^3+1)*h)) : s*C ≤ 32*h*K := by
  have d : s^3*(K/s^3+1) ≤ 2*K := by
    rw [Nat.mul_add,Nat.mul_one]
    rw [two_mul]
    exact Nat.add_le_add (Nat.mul_div_le _ _) hd
  calc
    s*C ≤ s*(16*s^2*((K/s^3+1)*h)) := Nat.mul_le_mul_left _ le
    _ = 16*h*(s^3*(K/s^3+1)) := by ring
    _ ≤ 16*h*(2*K) := Nat.mul_le_mul_left _ d
    _ = 32*h*K := by ring

def selected (E : Enumerator) (m : ℕ) (hm : 1 < m) (v : Verifier) :=
  (selectedPairs E v.n v.o (scale m ^ 3) v.gs ((dataFor m hm).family v.n)).length

/-- Cross-multiplied big-O estimate with explicit constant, before taking the limit. -/
theorem rate (E : Enumerator) (a A : ℕ) (ha : 1 ≤ a) (cost : ReplyBound E a A)
    (m : ℕ) (hm : 1 < m) (v : Verifier) (hn : v.n ≤ m) (hg : v.gs.length ≤ gCap m)
    (wide : width m < v.n) :
    m * selected E m hm v ≤ (32*(recordExponent a A+1))*bits m^a * 2^width m := by
  obtain ⟨_,pos,hd,_,hk⟩ := parameter_bounds m hm
  obtain ⟨le,ble⟩ := census_bounds m hm
  let H := recordExponent a A * bits m^a + 1
  let F := (dataFor m hm).family v.n
  have e := (dataFor m hm).width v.n hn
  have total : selected E m hm v ≤ F.length*((2^width m / scale m^3+1)*H) := by
    apply total_pair_budget E _ _ _ (width m) _ _ _ pos hd e
    intro rows hr
    have hw := e rows hr
    exact Nat.mul_le_mul_left _ (record_limit E a A ha cost m _ v rows hn hg (le.trans ble)
      (hw.le.trans (wide.le.trans hn)) (by rwa [hw]) ((dataFor m hm).bounded _ hn _ hr)
      (row_size m hm _ _ hr))
  have lo := (scale_bounds m hm).1
  have r := arithmetic (s := scale m) (K := 2^width m) (h := H) hd
    (total.trans (Nat.mul_le_mul_right _ (family_bound m hm _)))
  refine (Nat.mul_le_mul_right _ lo).trans (r.trans (Nat.mul_le_mul_right _ ?_))
  rw [Nat.mul_assoc,Nat.add_mul,Nat.one_mul]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.pow_pos (by unfold bits; omega)) _)

/-- Uniform little-o estimate. Every positive reciprocal target is eventually attained. -/
theorem vanishes (E : Enumerator) (a A : ℕ) (ha : 1 ≤ a) (cost : ReplyBound E a A)
    (L : ℕ) : ∃ N, ∀ m ≥ N, ∀ hm : 1 < m, ∀ v : Verifier, v.n ≤ m → v.gs.length ≤ gCap m →
      width m < v.n → L * selected E m hm v ≤ 2^width m := by
  let B := 32*(recordExponent a A+1)
  obtain ⟨N,u⟩ := dom (L*B*2^a) a
  refine ⟨N+2,?_⟩
  intro m big hm v hn hg wide
  have t : L*B*bits m^a ≤ m := by
    apply le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (bit_shift m hm) a))
    rw [Nat.mul_pow,← Nat.mul_assoc]
    exact u m (by omega)
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < m)
  calc
    m*(L * selected E m hm v) = L*(m*selected E m hm v) := by ring
    _ ≤ L*(B*bits m^a * 2^width m) := Nat.mul_le_mul_left _ (rate E a A ha cost m hm v hn hg wide)
    _ = L*B*bits m^a * 2^width m := by ring
    _ ≤ m * 2^width m := Nat.mul_le_mul_right _ t

end ProjectedCensusFV2Fraction

#print axioms ProjectedCensusFV2Fraction.arithmetic
#print axioms ProjectedCensusFV2Fraction.selected
#print axioms ProjectedCensusFV2Fraction.rate
#print axioms ProjectedCensusFV2Fraction.vanishes
