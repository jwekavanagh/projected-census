module
public import Research.Combinatorics.ProjectedCensusFV2AppendixCNF

@[expose] public section
namespace ProjectedCensusFV2AppendixSchedule
open ProjectedCensusFV8G ProjectedCensusFV2Envelope ProjectedCensusFV2Short
open ProjectedCensusFV2Masks ProjectedCensusFV2Bridge ProjectedCensusFV2AppendixCNF
open ProjectedCensusFV2Predicate

def lengthM (B : ℕ) (s : Verifier) := B + (s.n+s.gs.length+2)^20

theorem padding (B : ℕ) (s : Verifier) : (s.n+2)^20 ≤ lengthM B s :=
  (Nat.pow_le_pow_left (by omega : s.n+2 ≤ s.n+s.gs.length+2) _).trans (Nat.le_add_left _ _)

def H0 : Bound :=
  let m := input*(4*input+2)+1 + (2*input+3)
  let n := input+input+m
  n+2+(4*input+1+4*m+1)*(5+3*(n+2))

theorem lengths (B : ℕ) (s : Verifier) :
    sizeBound s (lengthM B s) ≤ H0.val (lengthM B s) := by
  let M := lengthM B s
  have base : s.n+s.gs.length+2 ≤ M :=
    (Nat.le_self_pow (by decide : 20 ≠ 0) _).trans (Nat.le_add_left _ _)
  have hn : s.n ≤ M := by omega
  have hg : s.gs.length ≤ M := by omega
  let m := M*(4*M+2)+1+(2*M+3)
  have l : M*(4*s.n+2)+1 ≤ m := by
    apply le_trans _ (Nat.le_add_right _ (2*M+3))
    gcongr
  have r : 2*s.n+3 ≤ m := by unfold m; omega
  let n := M+M+m
  have a : s.n+s.gs.length+2*s.n+3 ≤ n := by unfold n; omega
  have b : s.n+s.gs.length+(M*(4*s.n+2)+1) ≤ n := by unfold n; omega
  change max (envelope s) (envelopeFor s (M*(4*s.n+2)+1)) ≤
    n+2+(4*M+1+4*m+1)*(5+3*(n+2))
  unfold envelope envelopeFor
  apply max_le <;> exact Nat.add_le_add (by omega) (Nat.mul_le_mul (by omega) (by omega))

def trials (P : Bound) (A : ℕ) := 8*(A*factor P+1)

theorem enough (P : Bound) (A m k : ℕ) (h : k ≤ A*bits (P.val m)+1) :
    8*k ≤ bound m (trials P A) := by
  have u := Nat.mul_le_mul_left A (log_transfer P m _ le_rfl)
  change 8*k ≤ bits m * (8*(A*factor P+1))
  rw [Nat.mul_comm (bits m),Nat.mul_assoc,Nat.add_mul,Nat.mul_assoc A,one_mul]
  have pos : 0 < bits m := Nat.succ_pos _
  omega

theorem threshold (C : Comparator) (g : ℕ → ℕ) (A : ℕ)
    (growth : ∀ n, g n ≤ A*bits n)
    (correct : Threshold g (fun i v => v i) (answer C)) :
    Result (algorithm (lengthM 0) (trials H0 A) (fun _ => answer C))
      (lengthM 0) (trials H0 A) := by
  apply reconstruction _ _ _ (padding 0)
  intro s
  refine ⟨A*bits (H0.val (lengthM 0 s))+1,Nat.succ_pos _,enough _ _ _ _ le_rfl,?_⟩
  apply threshold_adapter g _ _ correct
  intro n hn
  apply (growth n).trans
  apply Nat.le_succ_of_le
  apply Nat.mul_le_mul_left
  apply Nat.succ_le_succ
  exact Nat.le_of_lt_succ ((Nat.log2_lt (n := n+2) (by omega)).mpr
    (lt_of_le_of_lt (Nat.add_le_add_right (hn.trans (lengths 0 s)) 2) Nat.lt_log2_self))

def commonLength (B : ℕ) (s : Verifier) := (paddedLength H0).val (lengthM B s)

theorem exact_arity (C : Comparator) (k : ℕ → ℕ) (A N : ℕ)
    (growth : ∀ H ≥ N, 1 ≤ k H ∧ k H ≤ A*bits H)
    (correct : ∀ H ≥ N, ExactAt H (k H) (fun i v => v i) (answer C)) :
    ∃ B, let c := trials (paddedLength H0) A
         Result (algorithm (lengthM B) c (fun s xs => answer C (padded (commonLength B s) xs)))
           (lengthM B) c := by
  obtain ⟨n,room⟩ := padding_room H0 1 A
  let B := n+N
  refine ⟨B,?_⟩
  apply reconstruction _ _ _ (padding B)
  intro s
  have low : B ≤ lengthM B s := Nat.le_add_right _ _
  have big : N ≤ commonLength B s := by
    change N ≤ (lengthM B s + 2)^(H0.deg+1)
    exact le_trans (by unfold B at *; omega : N ≤ lengthM B s+2)
      (Nat.le_self_pow (Nat.succ_ne_zero _) _)
  obtain ⟨pos,hi⟩ := growth _ big
  refine ⟨_,pos,enough (paddedLength H0) A (lengthM B s) _ (Nat.le_succ_of_le hi),?_⟩
  apply exact_adapter _ _ _ _ _ (correct _ big)
  have h := room (lengthM B s) (by unfold B at *; omega) (k (commonLength B s)) (by rw [pow_one]; exact hi)
  apply le_trans _ h
  gcongr
  exact lengths B s

end ProjectedCensusFV2AppendixSchedule

#print axioms ProjectedCensusFV2AppendixSchedule.lengthM
#print axioms ProjectedCensusFV2AppendixSchedule.padding
#print axioms ProjectedCensusFV2AppendixSchedule.H0
#print axioms ProjectedCensusFV2AppendixSchedule.lengths
#print axioms ProjectedCensusFV2AppendixSchedule.trials
#print axioms ProjectedCensusFV2AppendixSchedule.enough
#print axioms ProjectedCensusFV2AppendixSchedule.threshold
#print axioms ProjectedCensusFV2AppendixSchedule.commonLength
#print axioms ProjectedCensusFV2AppendixSchedule.exact_arity
