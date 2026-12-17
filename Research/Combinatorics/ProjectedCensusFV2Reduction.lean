module
public import Research.Combinatorics.ProjectedCensusFV2Interpolation

@[expose] public section
namespace ProjectedCensusFV2Reduction

open Polynomial ProjectedCensusFV2Interpolation ProjectedCensusFV2A ProjectedCensusFV2Hash

variable {F K : Type} [Field F] [Field K] {k : Nat}

/-- Cancel common factors without losing a single identity, even for an infinite family. -/
theorem cancel (E : F[X]) (pos : 0 < E.natDegree) (c : Fin k → F[X]) (nz : c ≠ 0) :
    ∃ a : Fin k → F[X], (∃ i, ¬ E ∣ a i) ∧
      ∀ w : Fin k → F[X], (∑ i, c i * w i) = 0 → (∑ i, a i * w i) = 0 := by
  classical
  obtain ⟨j,hj⟩ : ∃ j, c j ≠ 0 := Function.ne_iff.mp nz
  clear nz
  have ne : E ≠ 0 := by intro h; simp [h] at pos
  induction bound : (c j).natDegree using Nat.strong_induction_on generalizing c with
  | ind n ih =>
    by_cases h : ∃ i, ¬ E ∣ c i
    · exact ⟨c,h,fun _ e => e⟩
    push Not at h
    choose d hd using h
    have dj : d j ≠ 0 := by intro e; simp [hd j, e] at hj
    have lt : (d j).natDegree < n := by
      rw [hd j, natDegree_mul ne dj] at bound
      omega
    obtain ⟨a,ha,hw⟩ := ih _ lt d dj rfl
    refine ⟨a,ha,?_⟩
    intro w eq
    apply hw
    apply (mul_eq_zero.mp (show E * (∑ i, d i * w i) = 0 from ?_)).resolve_left ne
    simpa only [Finset.mul_sum, hd, mul_assoc] using eq

theorem reduce_roots [DecidableEq K] (E : F[X]) (pos : 0 < E.natDegree)
    (φ : F[X] →+* K) (ker : ∀ p, φ p = 0 → E ∣ p)
    (c : Fin k → F[X]) (nz : c ≠ 0) (S : Finset K)
    (identities : ∀ x ∈ S, ∃ w : Fin k → F[X],
      (∑ i, c i * w i) = 0 ∧ ∀ i, φ (w i) = x ^ i.val) :
    S.card ≤ k-1 := by
  obtain ⟨a,⟨j,hj⟩,keep⟩ := cancel E pos c nz
  let P := poly (fun i => φ (a i))
  have ne : P ≠ 0 := by
    intro e
    apply hj
    apply ker
    rw [← read_poly (fun i => φ (a i)) j]
    change P.coeff j.val = 0
    rw [e,coeff_zero]
  by_contra! large
  apply ne
  apply polynomial_zero_of_many_roots _ S
  · exact lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_monomial_le _).trans (by omega)) large
  · intro x hx
    obtain ⟨w,eq,red⟩ := identities x hx
    simpa only [P, poly, eval_finsetSum, eval_monomial, map_sum, map_mul, red, map_zero]
      using congrArg φ (keep w eq)

/-- A small image at every evaluation point would give too few constraints
to prevent interpolation, and hence too many roots after reduction. -/
theorem evaluation_spread [Fintype F] [DecidableEq F] [DecidableEq K]
    (s : Nat) (hs : 2 ≤ s) (q : Fintype.card F = 16*s^2)
    (E : F[X]) (pos : 0 < E.natDegree)
    (φ : F[X] →+* K) (ker : ∀ p, φ p = 0 → E ∣ p)
    (S : Finset K) (large : s^4 ≤ S.card)
    (w : K → Fin (s^4) → F[X])
    (degree : ∀ x ∈ S, ∀ i, (w x i).natDegree ≤ 4*(s-1)^2)
    (red : ∀ x ∈ S, ∀ i, φ (w x i) = x ^ i.val) :
    ∃ t : F, s^3 ≤ (S.image fun x i => (w x i).eval t).card := by
  classical
  by_contra! small
  let points (t : F) := S.image fun x i => (w x i).eval t
  let pairs (t : F) := (points t).image (Prod.mk t)
  let ps := (Finset.univ.biUnion pairs).toList
  obtain ⟨capacity,deg⟩ := interpolation_budget s hs
  have room : ps.length < s^4*(16*s^2/2) := by
    unfold ps
    rw [Finset.length_toList, Nat.mul_comm]
    apply lt_of_lt_of_le _ capacity
    apply lt_of_le_of_lt Finset.card_biUnion_le
    calc
      _ < ∑ _t : F, s^3 := by
        apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        intro t _
        exact lt_of_le_of_lt Finset.card_image_le (small t)
      _ = _ := by simp [q]
  have nz := (interpolation _ _ room).1
  have bound := reduce_roots E pos φ ker _ nz S (by
    intro x hx
    refine ⟨w x, ?_, red x hx⟩
    apply ProjectedCensusFV2Interpolation.identity _ _ room _ _ (degree x hx) (by rwa [q])
    intro t
    unfold ps
    rw [Finset.mem_toList]
    exact Finset.mem_biUnion.mpr ⟨t,Finset.mem_univ _,Finset.mem_image.mpr
      ⟨_,Finset.mem_image.mpr ⟨x,hx,rfl⟩,rfl⟩⟩)
  have : 0 < s^4 := by positivity
  omega

def digitProduct {R : Type} [CommMonoid R] (s : Nat) :
    (n : Nat) → (Fin n → R) → Nat → R
  | 0, _, _ => 1
  | n+1, f, i => f 0 ^ (i % s) * digitProduct s n (fun j => f j.succ) (i / s)

theorem digit_degree (s : Nat) (hs : 0 < s) (n : Nat) (f : Fin n → F[X])
    (deg : ∀ j, (f j).natDegree ≤ s-1) (i : Nat) :
    (digitProduct s n f i).natDegree ≤ n*(s-1)^2 := by
  induction n generalizing i with
  | zero => simp [digitProduct]
  | succ n ih =>
    rw [digitProduct, Nat.succ_mul, Nat.add_comm (n * (s-1)^2)]
    apply natDegree_mul_le_of_le _ (ih _ (fun j => deg j.succ) _)
    rw [sq]
    have := Nat.mod_lt i hs
    exact natDegree_pow_le.trans (Nat.mul_le_mul (by omega) (deg 0))

theorem digit_reduce (s : Nat) (hs : 0 < s) (n : Nat) (φ : F[X] →+* K)
    (x : K) (f : Fin n → F[X]) (red : ∀ j, φ (f j) = x ^ (s ^ j.val))
    (i : Nat) (hi : i < s^n) : φ (digitProduct s n f i) = x ^ i := by
  induction n generalizing i x with
  | zero =>
    rw [pow_zero] at hi
    simp [digitProduct, show i = 0 by omega]
  | succ n ih =>
    have lt : i / s < s^n := (Nat.div_lt_iff_lt_mul hs).mpr (by rwa [← pow_succ])
    have h : ∀ j : Fin n, φ (f j.succ) = (x^s) ^ (s^j.val) := by
      intro j
      rw [red, Fin.val_succ, pow_succ', pow_mul]
    rw [digitProduct, map_mul, map_pow, red, ih (x^s) _ h _ lt]
    simp only [Fin.val_zero, pow_zero, pow_one, ← pow_mul, ← pow_add, Nat.mod_add_div]

theorem digit_eval (s n : Nat) (f : Fin n → F[X]) (i : Nat) (t : F) :
    (digitProduct s n f i).eval t = digitProduct s n (fun j => (f j).eval t) i := by
  induction n generalizing i with
  | zero => simp [digitProduct]
  | succ n ih => rw [digitProduct, eval_mul, eval_pow, ih]; rfl

theorem four_spread [Fintype F] [DecidableEq F] [DecidableEq K]
    (s : Nat) (hs : 2 ≤ s) (q : Fintype.card F = 16*s^2)
    (E : F[X]) (pos : 0 < E.natDegree)
    (φ : F[X] →+* K) (ker : ∀ p, φ p = 0 → E ∣ p)
    (S : Finset K) (large : s^4 ≤ S.card)
    (f : K → Fin 4 → F[X])
    (degree : ∀ x ∈ S, ∀ j, (f x j).natDegree ≤ s-1)
    (red : ∀ x ∈ S, ∀ j, φ (f x j) = x ^ (s ^ j.val)) :
    ∃ t : F, s^3 ≤ (S.image fun x j => (f x j).eval t).card := by
  let w (x : K) (i : Fin (s^4)) := digitProduct s 4 (f x) i.val
  obtain ⟨t,ht⟩ := evaluation_spread s hs q E pos φ ker S large w
    (fun x hx i => digit_degree s (by omega) _ _ (degree x hx) _)
    (fun x hx i => digit_reduce s (by omega) _ φ _ _ (red x hx) _ i.isLt)
  refine ⟨t, ht.trans (image_refinement S _ _
    (fun y i => digitProduct s 4 y i.val) ?_)⟩
  intro x _
  funext i
  exact digit_eval s 4 (f x) i.val t

end ProjectedCensusFV2Reduction

#print axioms ProjectedCensusFV2Reduction.cancel
#print axioms ProjectedCensusFV2Reduction.reduce_roots
#print axioms ProjectedCensusFV2Reduction.evaluation_spread
#print axioms ProjectedCensusFV2Reduction.digitProduct
#print axioms ProjectedCensusFV2Reduction.digit_degree
#print axioms ProjectedCensusFV2Reduction.digit_reduce
#print axioms ProjectedCensusFV2Reduction.digit_eval
#print axioms ProjectedCensusFV2Reduction.four_spread
