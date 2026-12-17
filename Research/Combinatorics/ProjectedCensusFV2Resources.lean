module
public import Research.Combinatorics.ProjectedCensusFV8G
public import Mathlib.Data.Nat.Choose.Bounds


/-! Candidate arithmetic resource bridges. These statements quantify over
actual record counts and fixed integer powers. They do not assert that an
abstract Lean function is computable within a bit-machine clock. -/
@[expose] public section
namespace ProjectedCensusFV2Resources
open ProjectedCensusFV8B ProjectedCensusFV8C ProjectedCensusFV8G

theorem eventual_log_power (A a : Nat) :
    ∃ N : Nat, ∀ m ≥ N, A*(Nat.log 2 m+1)^a ≤ m := by
  -- Specialize the binomial argument from AsymptoticTransfer.choose_dominates
  -- here to keep the circuit lower-bound development out of this import tree.
  let C := 2^(a+1)*(a+1).factorial
  let T := 2*(a+1)+C*(A*2^a)
  have hT (n : ℕ) (hn : T ≤ n) : A*2^a*n^a ≤ n.choose (a+1) := by
    have cp : 0 < C := by unfold C; positivity
    unfold T at hn
    apply Nat.le_of_mul_le_mul_left _ cp
    calc
      _ = C*(A*2^a)*n^a := by ring
      _ ≤ n*n^a := Nat.mul_le_mul_right _ (by omega)
      _ = n^(a+1) := by rw [pow_succ,Nat.mul_comm]
      _ ≤ (2*(n+1-(a+1)))^(a+1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ C*n.choose (a+1) := by
        rw [Nat.mul_pow]
        unfold C
        rw [Nat.mul_assoc,← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial _ _)
  let N := 2^(T+a+1)
  refine ⟨N,fun m hm => ?_⟩
  have hm0 : 0 < m := lt_of_lt_of_le (by dsimp [N]; positivity) hm
  let t := Nat.log 2 m
  have ht : T+a+1 ≤ t := Nat.le_log_of_pow_le (by decide) hm
  have hlo : 2^t ≤ m := Nat.pow_log_le_self 2 (by omega)
  calc
    _ ≤ A*(2*t)^a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = (A*2^a)*t^a := by rw [Nat.mul_pow]; ring
    _ ≤ Nat.choose t (a+1) := hT t (by omega)
    _ ≤ 2^t := Nat.choose_le_two_pow t (a+1)
    _ ≤ m := hlo

-- The exact branch guard of FV8-G is satisfied whenever the actual reply
-- counts obey the derived logarithmic budget. No acceptance assumption.
theorem selected_pairs_fit (E : Enumerator) (p B z h : Nat)
    (P : ProjectionData p B (z^3)) (s : Verifier)
    (hp : 0<p) (hz : 0<z) (hd : z^3 ≤ 2^p)
    (hq : (P.family s.n).length ≤ 16*z^2) (hh : 64*h ≤ z)
    (hR : ∀ rows ∈ P.family s.n,
      Nat.log 2 (recordsFor E s.n s.o (z^3) s.gs rows).length+1 ≤ h) :
    (selectedPairs E s.n s.o (z^3) s.gs (P.family s.n)).length ≤ 2^(p-1) := by
  have hR' : ∀ rows ∈ P.family s.n,
      roundBudget (2^p) (z^3) (recordsFor E s.n s.o (z^3) s.gs rows).length ≤
        (2^p/(z^3)+1)*h := by
    intro rows hm
    unfold roundBudget
    exact Nat.mul_le_mul_left _ (hR rows hm)
  have htot := total_pair_budget E s.n s.o (z^3) p ((2^p/(z^3)+1)*h) s.gs
    (P.family s.n) (by positivity) hd (P.width s.n) hR'
  have hq' := Nat.mul_le_mul_right ((2^p/(z^3)+1)*h) hq
  have hhalf := pc_half_cap z (2^p) h hz hd hh
  have he : 2^p/2 = 2^(p-1) := by
    cases p with
    | zero => omega
    | succ p =>
      rw [pow_succ]
      change (2^p*2)/2 = 2^p
      omega
  rw [← he]
  exact htot.trans (hq'.trans hhalf)

-- Abstract arithmetic composition for quasipolynomial clocks represented
-- by dyadic upper lengths. The machine proof must supply the length bound.
def clock (a A L : Nat) : Nat := 2^(A*L^a)

theorem clock_compose (a A L H c : Nat) (h : H ≤ c*L) :
    clock a A H ≤ clock a (A*c^a) L := by
  unfold clock
  apply Nat.pow_le_pow_right (by decide : 0<2)
  calc
    A*H^a ≤ A*(c*L)^a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
    _ = (A*c^a)*L^a := by rw [Nat.mul_pow]; ring

theorem clock_multiply (a A B L : Nat) :
    clock a A L * clock a B L = clock a (A+B) L := by
  unfold clock
  rw [← pow_add, Nat.add_mul]

theorem clock_fixed_power (a A L r : Nat) :
    (clock a A L)^r = clock a (r*A) L := by
  unfold clock
  rw [← pow_mul]
  congr 1
  ring

end ProjectedCensusFV2Resources
#print axioms ProjectedCensusFV2Resources.eventual_log_power
#print axioms ProjectedCensusFV2Resources.selected_pairs_fit
#print axioms ProjectedCensusFV2Resources.clock_compose
#print axioms ProjectedCensusFV2Resources.clock_multiply
#print axioms ProjectedCensusFV2Resources.clock_fixed_power
