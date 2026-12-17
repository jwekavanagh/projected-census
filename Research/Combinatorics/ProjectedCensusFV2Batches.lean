module
public import Research.Combinatorics.ProjectedCensusFV2Exhaust
public import Research.Combinatorics.ProjectedCensusFV2VerifiedEval

/-! Machine evaluation in the shortening loop. The eager charge covers
all candidates even if the first accepted candidate ends the scan. -/
@[expose] public section
namespace ProjectedCensusFV2Batches
open ProjectedCensusFV8 ProjectedCensusFV8B ProjectedCensusFV8C ProjectedCensusFV8D
open ProjectedCensusFV8E ProjectedCensusFV8F ProjectedCensusFV8G ProjectedCensusFV2C
open ProjectedCensusFV2Envelope ProjectedCensusFV2Original ProjectedCensusFV2Inverse
open ProjectedCensusFV2Uniform ProjectedCensusFV2Bounded ProjectedCensusFV2Fallback
open ProjectedCensusFV2DirectBounds ProjectedCensusFV2Requests
open ProjectedCensusFV2Exhaust ProjectedCensusFV2VerifiedEval
open ProjectedCensusFV2Transducer (Halted result)
open ProjectedCensusFV2Evaluator (machine)
open ProjectedCensusFV2WireCodec (Word)

def test (s : Verifier) (w : Word) :=
  decide (result machine (fuel (s.n+s.gs.length)) (ProjectedCensusFV2Evaluator.input s w) = [true])

theorem test_eq (s : Verifier) (w : Word) (h : w.length = s.n) :
    test s w = acceptB s.n s.o s.gs w := by
  simp [test,(machine_spec s w h _ le_rfl).2]

def evaluate (s : Verifier) (ws : List Word) :=
  firstAccepted (test s) ws

theorem evaluate_eq (s : Verifier) (ws : List Word) (h : ∀ w ∈ ws, w.length = s.n) :
    evaluate s ws = firstAccepted (acceptB s.n s.o s.gs) ws := by
  unfold evaluate
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [firstAccepted,firstAccepted,test_eq _ _ (h w (by simp)),ih (fun x hx => h x (by simp [hx]))]

def candidates (E : Enumerator) (s : Verifier) (m : ℕ) :=
  smallCandidates E s.n s.o (scale m^4) s.gs

theorem widths (E : Enumerator) (s : Verifier) (m : ℕ) :
    ∀ w ∈ candidates E s m, w.length = s.n := by
  intro w hw
  obtain ⟨i,_,h⟩ := List.mem_flatMap.mp hw
  obtain ⟨z,_,hz⟩ := List.mem_flatMap.mp h
  unfold replyWords at hz
  split at hz
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
    exact bits_length _ _ _
  · simp at hz

def step (E : Enumerator) (m : ℕ) (hm : 1 < m) (s : Verifier) : SearchStep :=
  if wide : width m < s.n then
    match evaluate s (candidates E s m) with
    | some w => .inl (some w)
    | none =>
      let ps := selectedPairs E s.n s.o (scale m^3) s.gs ((dataFor m hm).family s.n)
      if ps.length = 0 then .inl none
      else if ps.length ≤ 2^(width m-1) then
        let I := inverses (tables m) (width m)
        .inr (shorten _ I s ps wide,decodeWord _ I s ps)
      else .inl (evaluate s (domain s))
  else .inl (evaluate s (domain s))

theorem step_eq (E : Enumerator) (m : ℕ) (hm : 1 < m) :
    step E m hm = ProjectedCensusFV2Cache.next m hm E := by
  funext s
  unfold step
  rw [evaluate_eq _ _ (widths E s m),evaluate_eq _ _ (search_domain s).2.2]
  rfl

def batchStep (f : Word → Word) (m : ℕ) (hm : 1 < m) (s : Verifier) :=
  let ys := ProjectedCensusFV2Cache.memo f (ProjectedCensusFV2Requests.batch m hm s)
  step (ProjectedCensusFV2Cache.fetch ys) m hm s

theorem batch_eq (f : Word → Word) (m : ℕ) (hm : 1 < m) :
    batchStep f m hm = ProjectedCensusFV2Cache.cached m hm f := by
  funext s
  simp only [batchStep,step_eq,ProjectedCensusFV2Cache.cached]

def planned (E : Enumerator) (m : ℕ) (hm : 1 < m) (s : Verifier) : List Word :=
  if width m < s.n then
    candidates E s m ++
      (if 2^(width m-1) < (selectedPairs E s.n s.o (scale m^3) s.gs
        ((dataFor m hm).family s.n)).length then domain s else [])
  else domain s

theorem planned_width (E : Enumerator) (m : ℕ) (hm : 1 < m) (s : Verifier) :
    ∀ w ∈ planned E m hm s, w.length = s.n := by
  intro w h
  unfold planned at h
  split at h
  · rcases List.mem_append.mp h with hs|hs
    · exact widths E s m w hs
    · split at hs
      · exact (search_domain s).2.2 w hs
      · simp at hs
  · exact (search_domain s).2.2 w h

theorem count (E : Enumerator) (m : ℕ) (hm : 1 < m) (s : Verifier) (k : ℕ)
    (h : (s.n ≤ width m ∨ overflow E m hm s) → (domain s).length ≤ k) :
    (planned E m hm s).length ≤ (candidates E s m).length + k := by
  unfold planned
  split
  · rw [List.length_append]
    apply Nat.add_le_add le_rfl
    split
    · exact h (.inr (by assumption))
    · exact Nat.zero_le _
  · exact (h (.inl (by omega))).trans (Nat.le_add_left _ _)

def cost (s : Verifier) (w : Word) :=
  (ProjectedCensusFV2Evaluator.input s w).length + fuel (s.n+s.gs.length) + 1

theorem cost_spec (s : Verifier) (w : Word) (hw : w.length = s.n) (N : ℕ)
    (h : s.n+s.gs.length ≤ N) :
    Halted machine (fuel (s.n+s.gs.length)) (ProjectedCensusFV2Evaluator.input s w) ∧
    cost s w ≤ 2*fuel N+1 := by
  have h1 := input_length s w hw N h
  have h2 := fuel_mono h
  exact ⟨(machine_spec s w hw _ le_rfl).1,by unfold cost; omega⟩

end ProjectedCensusFV2Batches

#print axioms ProjectedCensusFV2Batches.test
#print axioms ProjectedCensusFV2Batches.test_eq
#print axioms ProjectedCensusFV2Batches.evaluate
#print axioms ProjectedCensusFV2Batches.evaluate_eq
#print axioms ProjectedCensusFV2Batches.candidates
#print axioms ProjectedCensusFV2Batches.widths
#print axioms ProjectedCensusFV2Batches.step
#print axioms ProjectedCensusFV2Batches.step_eq
#print axioms ProjectedCensusFV2Batches.batchStep
#print axioms ProjectedCensusFV2Batches.batch_eq
#print axioms ProjectedCensusFV2Batches.planned
#print axioms ProjectedCensusFV2Batches.planned_width
#print axioms ProjectedCensusFV2Batches.count
#print axioms ProjectedCensusFV2Batches.cost
#print axioms ProjectedCensusFV2Batches.cost_spec
