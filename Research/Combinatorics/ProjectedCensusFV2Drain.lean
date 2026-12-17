module
public import Research.Combinatorics.ProjectedCensusFV2Inclusion

/-! Continue a finite table after its first halt. Skip a delimiter
on stack zero, then append the rest of that stack to the output. -/
@[expose] public section
namespace ProjectedCensusFV2Drain
open ProjectedCensusFV2Transducer ProjectedCensusFV2WireCodec
open ProjectedCensusFV2Splice ProjectedCensusFV2SpliceSteps ProjectedCensusFV2Composition
open ProjectedCensusFV2Time ProjectedCensusFV2Envelope
variable {q k : ℕ}

variable (M : Table q k)

def extra : Table (q+1) k :=
  Fin.lastCases (motive := fun _ => Bank k Cell → Answer (q+1) k)
    (fun t => (t 0).map fun b => (Fin.last _,fun _ => (none,none),some b))
    (fun i t => some (match M i t with
      | none => (Fin.last _,fun _ => (none,none),none)
      | some (j,f,b) => (j.castSucc,f,b)))

def lift (s : State q k) : State (q+1) k := ⟨s.label.castSucc,s.tapes,s.rev⟩
def drop (ts : Stacks k) : Stacks k := fun i => (ts i).tail

theorem lift_tick (s : State q k) :
    tick (extra M) (lift s) = some (match tick M s with
      | none => ⟨Fin.last _,drop s.tapes,s.rev⟩
      | some t => lift t) := by
  simp only [tick,extra,lift,Fin.lastCases_castSucc]
  cases M s.label (fun i => (s.tapes i).head?) with
  | none => rfl
  | some p => obtain ⟨i,f,b⟩ := p; rfl

theorem lift_run (s : State q k) (n : ℕ) :
    ∃ i ≤ n, run (extra M) i (lift s) = lift (run M n s) := by
  induction n generalizing s with
  | zero => exact ⟨0,le_rfl,rfl⟩
  | succ n ih =>
    rw [run]
    cases h : tick M s with
    | none => exact ⟨0,Nat.zero_le _,rfl⟩
    | some t =>
      obtain ⟨i,le,e⟩ := ih t
      refine ⟨i+1,Nat.succ_le_succ le,?_⟩
      rw [run,lift_tick,h]
      exact e

theorem last_run (x : Word) (ts : Stacks k) (v : Word) (h : ts 0 = x) :
    let s := run (extra M) x.length ⟨Fin.last _,ts,v⟩
    tick (extra M) s = none ∧ s.rev.reverse = v.reverse ++ x := by
  induction x generalizing ts v with
  | nil =>
    simp only [List.length_nil,run,tick,extra,Fin.lastCases_last,h,List.head?_nil,
      Option.map_none,List.append_nil,and_self]
  | cons b x ih =>
    have e : tick (extra M) ⟨Fin.last _,ts,v⟩ =
        some ⟨Fin.last _,drop ts,b::v⟩ := by
      simp only [tick,extra,Fin.lastCases_last,h]
      rfl
    simp only [List.length_cons,run,e]
    simpa using ih (drop ts) (b::v) (by simp [drop,h])

theorem append (x : Word) (n u : ℕ) (h : Halted M n x)
    (le : n+1+((run M n (start x)).tapes 0).tail.length ≤ u) :
    Halted (extra M) u x ∧ result (extra M) u x =
      result M n x ++ ((run M n (start x)).tapes 0).tail := by
  let s := run M n (start x)
  let y := (s.tapes 0).tail
  obtain ⟨i,hi,e⟩ := lift_run M (start x) n
  change run (extra M) i (start x) = lift s at e
  have g : run (extra M) (i+1) (start x) = ⟨Fin.last _,drop s.tapes,s.rev⟩ := by
    rw [run_add,e,run,lift_tick,show tick M s = none from h]
    rfl
  obtain ⟨stop,out⟩ := last_run M y (drop s.tapes) s.rev rfl
  have endRun : Halted (extra M) (i+1+y.length) x := by
    rw [Halted,run_add,g]
    exact stop
  obtain ⟨a,b⟩ := stable _ _ u _ endRun ((Nat.add_le_add_right (Nat.succ_le_succ hi) _).trans le)
  exact ⟨a,b.trans (by rw [result,run_add,g]; exact out)⟩

end ProjectedCensusFV2Drain

#print axioms ProjectedCensusFV2Drain.extra
#print axioms ProjectedCensusFV2Drain.lift
#print axioms ProjectedCensusFV2Drain.drop
#print axioms ProjectedCensusFV2Drain.lift_tick
#print axioms ProjectedCensusFV2Drain.lift_run
#print axioms ProjectedCensusFV2Drain.last_run
#print axioms ProjectedCensusFV2Drain.append
