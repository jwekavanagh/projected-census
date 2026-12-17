module
public import Research.Combinatorics.ProjectedCensusFV2Fallback

@[expose] public section
namespace ProjectedCensusFV2DirectBounds
open ProjectedCensusFV8G ProjectedCensusFV8D ProjectedCensusFV2Envelope
open ProjectedCensusFV2Masks ProjectedCensusFV2Bridge ProjectedCensusFV2Fallback
open ProjectedCensusFV2Original ProjectedCensusFV2Uniform
open ProjectedCensusFV2Exact ProjectedCensusFV2Projection ProjectedCensusFV2Bounded

def lengthBound (B : ℕ) : Bound :=
  let g := 4*input+1
  let n := input+g+2*input+3
  num B + 4*(n+2+(4*g+1+4*(2*input+3)+1)*(5+3*(n+2)))+6

theorem common_bound (B : ℕ) (cs : CNF) (d : ℕ) :
    common B (verifier (extent cs d) cs (extent_spec cs d).2) ≤
      (lengthBound B).val (cnfSize cs d) := by
  let m := cnfSize cs d
  let s := verifier (extent cs d) cs (extent_spec cs d).2
  obtain ⟨hn,hg⟩ := initial_bound _ _ (extent_spec cs d).2
  have n : s.n ≤ m := hn.trans (by unfold m cnfSize; omega)
  have g : s.gs.length ≤ 4*m+1 := hg.trans (by unfold budget m cnfSize; omega)
  let u := m+(4*m+1)+2*m+3
  have le : s.n+s.gs.length+2*s.n+3 ≤ u := by unfold u; omega
  change B+4*envelope s+6 ≤ B+4*(u+2+(4*(4*m+1)+1+4*(2*m+3)+1)*(5+3*(u+2)))+6
  dsimp only [envelope]
  gcongr

theorem outputs (s : Verifier) (d l : ℕ) (hl : 1 ≤ l) (D : Data (dimension d l))
    (f : Inputs → Coordinates l) : (candidates s d l D f).length < 2*(2^l)^2 := by
  let _ := D.field
  let _ := D.finite
  let _ := D.dec
  simp only [candidates,output,Finset.length_sort,ProjectedCensusFV2Masks.enumerate]
  cases d with
  | zero =>
    simp only [ProjectedCensusFV2E.decode,Finset.card_singleton]
    have : 0 < (2^l : ℕ)^2 := by positivity
    omega
  | succ j =>
    rw [← coordinate_card l]
    apply ProjectedCensusFV2Hash.survivor_bound _ _ (coordinateProjection_surjective _ _)
    · rw [coordinate_card]
      exact (dimension_bounds _ _).2.1
    · rw [coordinate_card]
      exact Nat.le_self_pow (by omega) 2

def constant (B A a : ℕ) := 3+2*(A*factor (lengthBound B)^a)

theorem replies (a A B : ℕ) (k : Verifier → ℕ) (f : Verifier → Inputs → ℕ → Bool)
    (positive : ∀ s, 1 ≤ k s) (growth : ∀ s, k s ≤ A*bits (common B s)^a+1) :
    ReplyBound (toCNF (decoder k f)) a (constant B A a) := by
  intro cs d
  let s := verifier (extent cs d) cs (extent_spec cs d).2
  apply (outputs s d (k s) (positive s) (ProjectedCensusFV2Explicit.parameters d (k s))
    (coordinates (k s) (f s))).le.trans
  have log := log_transfer _ _ _ (common_bound B cs d)
  have le := (growth s).trans (Nat.add_le_add_right (Nat.mul_le_mul_left A
    (Nat.pow_le_pow_left log a)) 1)
  rw [mul_pow,← Nat.mul_assoc] at le
  have pos : 0 < bits (cnfSize cs d)^a := Nat.pow_pos (by unfold bits; omega)
  unfold clock constant
  rw [← pow_mul,← pow_succ',Nat.add_mul,Nat.mul_assoc 2]
  apply Nat.pow_le_pow_right (by decide)
  omega

open ProjectedCensusFV2Inverse

def NoFallback (E : CircuitList) :=
  ∃ N, ∀ x : List Bool, N ≤ x.length → ∀ v, checked x = some v →
    ∀ hm : 1 < budget x, ∀ j ≤ v.n,
    let m := budget x
    let s := reached (toCNF E) m hm v j
    width m < s.n →
    (selectedPairs (toCNF E) s.n s.o (scale m ^ 3) s.gs
      ((dataFor m hm).family s.n)).length ≤ 2^(width m-1)

def VerifiedSearch (E : CircuitList) :=
  Covers E ∧ NoFallback E ∧
  ∀ x, (∀ w, search E x = some w → ValidWitness x w ∧ w.length ≤ x.length) ∧
    (search E x = none ↔ ¬ SAT x)

theorem threshold (C : Comparator) (g : ℕ → ℕ) (A a : ℕ) (ha : 1 ≤ a)
    (growth : ∀ n, g n ≤ A*bits n^a)
    (correct : Threshold g (fun i v => v i) (answer C)) :
    VerifiedSearch (decoder (arity A a) (fun _ => answer C)) := by
  obtain ⟨cov,searchOk⟩ := ProjectedCensusFV2Bridge.threshold C g A a growth correct
  refine ⟨cov,eventual_no_fallback _ a _ ha (replies a A 0 _ _ (fun s => Nat.succ_pos _) ?_),searchOk⟩
  intro s
  unfold arity
  apply Nat.succ_le_succ
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  apply Nat.succ_le_succ
  exact Nat.le_of_lt_succ ((Nat.log2_lt (n := envelope s+2) (by omega)).mpr
    (lt_of_le_of_lt (by unfold common; omega : envelope s+2 ≤ common 0 s+2) Nat.lt_log2_self))

theorem exact_arity (C : Comparator) (k : ℕ → ℕ) (A a N : ℕ) (ha : 1 ≤ a)
    (growth : ∀ H ≥ N, 1 ≤ k H ∧ k H ≤ A*bits H^a)
    (correct : ∀ H ≥ N, ExactAt H (k H) (fun i v => v i) (answer C)) :
    ∃ B, (∀ s, k (common B s) + 2*envelope s + 2 ≤ common B s) ∧
      VerifiedSearch (decoder (fun s => k (common B s))
        (fun s xs => answer C (padded (common B s) xs))) := by
  obtain ⟨M,hM⟩ := dom (2*A) a
  let B := N+M
  have big (s : Verifier) : N ≤ common B s := by unfold common B; omega
  have room (s : Verifier) : k (common B s) + 2*envelope s + 2 ≤ common B s := by
    have h := hM (common B s + 2) (by unfold common B; omega)
    rw [Nat.mul_assoc] at h
    have u := (growth _ (big s)).2
    unfold bits at u
    unfold common at *
    omega
  have pos := fun s => (growth _ (big s)).1
  have cost := replies a A B (fun s => k (common B s))
    (fun s xs => answer C (padded (common B s) xs)) pos
    (fun s => Nat.le_succ_of_le (growth _ (big s)).2)
  obtain ⟨cov,searchOk⟩ := decoder_correct (fun s => k (common B s))
    (fun s xs => answer C (padded (common B s) xs)) pos
    (fun s => exact_adapter _ _ _ _ _ (correct _ (big s)) (room s))
  exact ⟨B,room,cov,eventual_no_fallback _ a _ ha cost,searchOk⟩

end ProjectedCensusFV2DirectBounds

#print axioms ProjectedCensusFV2DirectBounds.lengthBound
#print axioms ProjectedCensusFV2DirectBounds.common_bound
#print axioms ProjectedCensusFV2DirectBounds.outputs
#print axioms ProjectedCensusFV2DirectBounds.constant
#print axioms ProjectedCensusFV2DirectBounds.replies
#print axioms ProjectedCensusFV2DirectBounds.NoFallback
#print axioms ProjectedCensusFV2DirectBounds.VerifiedSearch
#print axioms ProjectedCensusFV2DirectBounds.threshold
#print axioms ProjectedCensusFV2DirectBounds.exact_arity
