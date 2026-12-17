module
public import Research.Combinatorics.ProjectedCensusFV2ComparatorCost

/-! A schedule chooses an arity from the circuit alone and prepares each
tuple for the machine. Its correctness and its size conditions are distinct. -/
@[expose] public section
namespace ProjectedCensusFV2Plan
open ProjectedCensusFV2Envelope ProjectedCensusFV2WireCodec ProjectedCensusFV2Transducer
open ProjectedCensusFV2Masks ProjectedCensusFV2Bridge ProjectedCensusFV2DirectBounds
open ProjectedCensusFV2TupleClock
open ProjectedCensusFV2Explicit ProjectedCensusFV2Projection ProjectedCensusFV8G
open ProjectedCensusFV2ComparatorCost ProjectedCensusFV2Original ProjectedCensusFV2WireAPI
open ProjectedCensusFV2Fallback ProjectedCensusFV2Uniform ProjectedCensusFV2WireBounds

structure Plan where
  length : Verifier → ℕ
  prepare : Verifier → Inputs → Inputs

variable {Q K : ℕ} (M : Table Q K)

def Fits (P : Plan) (A a B : ℕ) :=
  ∀ s, (1 ≤ P.length s ∧ P.length s ≤ A*bits (common B s)^a+1) ∧
    ∀ xs : Inputs, xs.length = P.length s → (∀ x ∈ xs, x.length ≤ envelope s) →
      (P.prepare s xs).length = P.length s ∧ ∀ x ∈ P.prepare s xs, x.length ≤ common B s

def answers (C : ℕ) (P : Plan) (s : Verifier) (xs : Inputs) :=
  answer (comparator M C) (P.prepare s xs)

def Good (C : ℕ) (P : Plan) :=
  ∀ s, Excludes (fun i v => v i) (P.length s) (envelope s) (answers M C P s)

def direct (C : ℕ) (P : Plan) := decoder P.length (answers M C P)

theorem correct (A a B C : ℕ) (P : Plan) (ha : 1 ≤ a)
    (hp : Fits P A a B) (hg : Good M C P) : VerifiedSearch (direct M C P) := by
  have pos := fun s => (hp s).1.1
  obtain ⟨cov,ok⟩ := decoder_correct P.length (answers M C P) pos hg
  exact ⟨cov,eventual_no_fallback _ _ _ ha
    (replies a A B _ _ pos (fun s => (hp s).1.2)),ok⟩

def thresholdPlan (A a : ℕ) : Plan := ⟨arity A a,fun _ xs => xs⟩

theorem threshold_spec (g : ℕ → ℕ) (A a C : ℕ) (growth : ∀ n, g n ≤ A*bits n^a)
    (ok : Threshold g (fun i v => v i) (answer (comparator M C))) :
    Fits (thresholdPlan A a) A a 0 ∧ Good M C (thresholdPlan A a) := by
  have mono (n m : ℕ) (le : n ≤ m) : A*bits n^a ≤ A*bits m^a := by
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    apply Nat.succ_le_succ
    exact Nat.le_of_lt_succ ((Nat.log2_lt (n := n+2) (by omega)).mpr
      (lt_of_le_of_lt (Nat.add_le_add_right le 2) Nat.lt_log2_self))
  constructor
  · intro s
    have le : envelope s ≤ common 0 s := by unfold common; omega
    exact ⟨⟨Nat.succ_pos _,Nat.succ_le_succ (mono _ _ le)⟩,
      fun xs len h => ⟨len,fun x hx => (h x hx).trans le⟩⟩
  · intro s
    exact threshold_adapter g _ _ ok _ _ (fun n hn =>
      (growth n).trans (Nat.le_succ_of_le (mono _ _ hn)))

def exactPlan (k : ℕ → ℕ) (B : ℕ) : Plan :=
  ⟨fun s => k (common B s),fun s => padded (common B s)⟩

theorem exact_spec (k : ℕ → ℕ) (A a C N : ℕ)
    (growth : ∀ H ≥ N, 1 ≤ k H ∧ k H ≤ A*bits H^a)
    (ok : ∀ H ≥ N, ExactAt H (k H) (fun i v => v i) (answer (comparator M C))) :
    ∃ B ≥ N, Fits (exactPlan k B) A a B ∧ Good M C (exactPlan k B) := by
  obtain ⟨u,h⟩ := dom (2*A) a
  let B := N+u
  have big (s : Verifier) : N ≤ common B s := by unfold common B; omega
  have room (s : Verifier) : k (common B s)+2*envelope s+2 ≤ common B s := by
    have t := h (common B s + 2) (by unfold common B; omega)
    rw [Nat.mul_assoc] at t
    have z := (growth _ (big s)).2
    unfold bits at z
    unfold common at *
    omega
  refine ⟨B,Nat.le_add_right _ _,?_,fun s => exact_adapter _ _ _ _ _ (ok _ (big s)) (room s)⟩
  intro s
  obtain ⟨lo,hi⟩ := growth _ (big s)
  refine ⟨⟨lo,Nat.le_succ_of_le hi⟩,?_⟩
  intro xs len sizes
  change xs.length = k (common B s) at len
  have length : (padded (common B s) xs).length = xs.length := by simp [padded]
  refine ⟨length.trans len,?_⟩
  intro x hx
  change x ∈ padded (common B s) xs at hx
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
  have lt := hi.trans_eq length
  simp only [padded,List.getElem_mapIdx]
  apply (pad_length _ _ _ _).le
  have := sizes _ (List.getElem_mem lt)
  have := room s
  omega

end ProjectedCensusFV2Plan

#print axioms ProjectedCensusFV2Plan.Plan
#print axioms ProjectedCensusFV2Plan.Fits
#print axioms ProjectedCensusFV2Plan.answers
#print axioms ProjectedCensusFV2Plan.Good
#print axioms ProjectedCensusFV2Plan.direct
#print axioms ProjectedCensusFV2Plan.correct
#print axioms ProjectedCensusFV2Plan.thresholdPlan
#print axioms ProjectedCensusFV2Plan.threshold_spec
#print axioms ProjectedCensusFV2Plan.exactPlan
#print axioms ProjectedCensusFV2Plan.exact_spec
