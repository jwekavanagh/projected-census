module
public import Research.Combinatorics.ProjectedCensusFV2WireAPI

/-! A deterministic finite control with a fixed number of binary stacks.
Stack zero starts with the input, head first. Other stacks and the write-only
output start empty. A tick sees only the tops and state, replaces each top
by zero, one or two symbols and emits at most one bit. A missing instruction
halts. The table is finite independently of the input and the clock. -/
@[expose] public section
namespace ProjectedCensusFV2Transducer
open ProjectedCensusFV2Envelope ProjectedCensusFV2WireAPI ProjectedCensusFV2WireCodec
open ProjectedCensusFV2DirectBounds

abbrev Cell := Option Bool
abbrev Patch := Cell × Cell
abbrev Stacks (k : ℕ) := Fin (k+1) → Word
abbrev Table (q k : ℕ) := Fin (q+1) → (Fin (k+1) → Cell) →
  Option (Fin (q+1) × (Fin (k+1) → Patch) × Cell)

structure State (q k : ℕ) where
  label : Fin (q+1)
  tapes : Stacks k
  rev : Word

variable {q k : ℕ} (M : Table q k)

def start (x : Word) : State q k :=
  ⟨0,fun i => if i = 0 then x else [],[]⟩

def push (c : Cell) (x : Word) : Word := c.toList ++ x

def tick (s : State q k) : Option (State q k) :=
  (M s.label (fun i => (s.tapes i).head?)).map fun (l,f,b) =>
    ⟨l,fun i => push (f i).1 (push (f i).2 (s.tapes i).tail),push b s.rev⟩

def run : ℕ → State q k → State q k
  | 0,s => s
  | n+1,s => match tick M s with
    | none => s
    | some t => run n t

theorem output_step (s t : State q k) (h : tick M s = some t) :
    t.rev.length ≤ s.rev.length + 1 := by
  unfold tick at h
  obtain ⟨⟨l,f,b⟩,_,rfl⟩ := Option.map_eq_some_iff.mp h
  cases b <;> simp [push]

theorem length_run (n : ℕ) (s : State q k) :
    (run M n s).rev.length ≤ s.rev.length+n := by
  induction n generalizing s with
  | zero => simp [run]
  | succ n ih =>
    rw [run]
    split
    · omega
    · rename_i t h
      have := output_step M s t h
      exact (ih t).trans (by omega)

theorem run_add (n r : ℕ) (s : State q k) :
    run M (n+r) s = run M r (run M n s) := by
  induction n generalizing s with
  | zero => simp [run]
  | succ n ih =>
    rw [Nat.succ_add,run,run]
    split
    · cases r <;> simp_all [run]
    · exact ih _

def result (n : ℕ) (x : Word) : Word := (run M n (start x)).rev.reverse

def Halted (n : ℕ) (x : Word) := tick M (run M n (start x)) = none

theorem stable (n r : ℕ) (x : Word) (h : Halted M n x) (hr : n ≤ r) :
    Halted M r x ∧ result M r x = result M n x := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hr
  have e : run M (n+u) (start x) = run M n (start x) := by
    rw [run_add]
    cases u with
    | zero => rfl
    | succ u => rw [run,show tick M (run M n (start x)) = none from h]
  simp only [Halted,result,e]
  exact ⟨h,trivial⟩

def algorithm (a A : ℕ) (x : Word) := result M (clock a A x.length) x

theorem writes (a A : ℕ) : Writes (algorithm M a A) a A := by
  intro s d _
  simp only [algorithm,result,List.length_reverse]
  exact (length_run M _ _).trans (by simp [start])

def Enumerates (a A : ℕ) :=
  (∀ (s : ProjectedCensusFV8G.Verifier) d, d ≤ s.n →
    Halted M (clock a A (encode s d).length) (encode s d)) ∧
  ProjectedCensusFV2WireAPI.Singleton (algorithm M a A)

theorem search (a A : ℕ) (ha : 1 ≤ a) (h : Enumerates M a A) :
    VerifiedSearch (adapt (algorithm M a A)) :=
  reconstruction _ a A ha h.2 (writes M a A)

end ProjectedCensusFV2Transducer

#print axioms ProjectedCensusFV2Transducer.State
#print axioms ProjectedCensusFV2Transducer.start
#print axioms ProjectedCensusFV2Transducer.push
#print axioms ProjectedCensusFV2Transducer.tick
#print axioms ProjectedCensusFV2Transducer.run
#print axioms ProjectedCensusFV2Transducer.output_step
#print axioms ProjectedCensusFV2Transducer.length_run
#print axioms ProjectedCensusFV2Transducer.run_add
#print axioms ProjectedCensusFV2Transducer.result
#print axioms ProjectedCensusFV2Transducer.Halted
#print axioms ProjectedCensusFV2Transducer.stable
#print axioms ProjectedCensusFV2Transducer.algorithm
#print axioms ProjectedCensusFV2Transducer.writes
#print axioms ProjectedCensusFV2Transducer.Enumerates
#print axioms ProjectedCensusFV2Transducer.search
