module
public import Research.Combinatorics.ProjectedCensusFV2LoopClock

@[expose] public section
namespace ProjectedCensusFV2CapTable
open ProjectedCensusFV2WireCodec ProjectedCensusFV2Transducer
variable {q k : ℕ}

open ProjectedCensusFV2Repeat ProjectedCensusFV2Splice
open ProjectedCensusFV2SpliceSteps (hold)
open ProjectedCensusFV8C (encodeNat)
variable (M : Table q k)

def limited (i : Fin (q+1)) (t : Ports k) : Op q k :=
  match counter t with
  | none => none
  | some _ => (M i (work t)).map fun (j,f,o) =>
    (inner j,patches f (none,none) (keep (buffer t)),o)

def machine : Table (5+q) (width k 0) :=
  Fin.addCases (m := 5) (n := q+1) (motive := fun _ => Ports k → Op q k)
    (fun i t => if i = 1 then some (inner 0,keep ∘ t,none)
      else ProjectedCensusFV2Repeat.control q i t) (limited M)

def state (c : Word) (s : State q k) : State (5+q) (width k 0) :=
  ⟨inner s.label,tapes s.tapes c [],s.rev⟩

theorem sim (c : Word) (s : State q k) :
    tick (machine M) (state (true::c) s) = (tick M s).map (state c) := by
  have e (j : Fin (q+1)) : machine M (inner j) = limited M j := by simp [machine,inner]
  simp only [tick,state,e,limited,counter,tapes,merge_mid,List.head?_cons,
    ProjectedCensusFV2RunInside.work_eq,merge_left,buffer,merge_right]
  cases M s.label (fun j => (s.tapes j).head?) with
  | none => rfl
  | some d =>
    obtain ⟨j,f,b⟩ := d
    simp only [Option.map_some,state,tapes,patches]
    congr 2
    apply ProjectedCensusFV2Splice.ext
    · intro i; simp only [merge_left]
    · simp only [merge_mid]; rfl
    · intro i; simp only [merge_right,hold]

theorem limit (s : State q k) (n : ℕ) :
    let t := run (machine M) n (state (List.replicate n true) s)
    tick (machine M) t = none ∧ t.rev = (run M n s).rev := by
  induction n generalizing s with
  | zero =>
    have e (j : Fin (q+1)) : machine M (inner j) = limited M j := by simp [machine,inner]
    simp only [run,List.replicate_zero,state,tick,e,limited,counter,tapes,
      merge_mid,List.head?_nil,Option.map_none,and_self]
  | succ n ih =>
    simp only [List.replicate_succ,run,sim]
    cases h : tick M s with
    | none => exact ⟨by simp only [Option.map_none,sim,h],rfl⟩
    | some t => exact ih t

theorem read_tick (b : Bool) (x c : Word) :
    tick (machine M) (config q 0 (loaded k (b::x)) c [] []) =
      some (config q (if b then 0 else 1) (loaded k x) (push (if b then some true else none) c) [] []) := by
  have e : machine M (slot q 0) = repeatTable M (slot q 0) := by
    simp [machine,repeatTable,slot]
  rw [← ProjectedCensusFV2LoopIO.read_tick M]
  simp only [tick,config,e]

theorem read_count (n : ℕ) (x c : Word) :
    run (machine M) (n+1) (config q 0 (loaded k (encodeNat n ++ x)) c [] []) =
      ready q k x (List.replicate n true ++ c) := by
  induction n generalizing c with
  | zero =>
    change run _ 1 (config q 0 (loaded k (false::x)) c [] []) = _
    rw [run,read_tick]; rfl
  | succ n ih =>
    rw [encodeNat,List.replicate_succ,List.cons_append,List.cons_append,run,read_tick,
      ← List.replicate_succ,List.replicate_succ']
    conv_rhs => rw [List.append_assoc,List.singleton_append]
    exact ih (true::c)


theorem enter (x c : Word) :
    tick (machine M) (ready q k x c) = some (state c (start x)) := by
  have e (t : Ports k) : machine M (slot q 1) t =
      some (inner 0,keep ∘ t,none) := by simp [machine,slot]
  simp only [tick,ready,config,e,Option.map_some,Function.comp_apply,hold]
  rfl

theorem capped (x : Word) (n : ℕ) :
    Halted (machine M) (2*n+2) (encodeNat n ++ x) ∧
    result (machine M) (2*n+2) (encodeNat n ++ x) = result M n x := by
  have e : run (machine M) (2*n+2) (start (encodeNat n ++ x)) =
      run (machine M) n (state (List.replicate n true) (start x)) := by
    rw [show 2*n+2 = (n+1)+(n+1) by omega,run_add,← ProjectedCensusFV2LoopIO.initial,
      read_count,List.append_nil,run,enter]
  obtain ⟨ok,r⟩ := limit M (start x) n
  rw [Halted,result,e]
  exact ⟨ok,congrArg List.reverse r⟩

end ProjectedCensusFV2CapTable

#print axioms ProjectedCensusFV2CapTable.limited
#print axioms ProjectedCensusFV2CapTable.machine
#print axioms ProjectedCensusFV2CapTable.state
#print axioms ProjectedCensusFV2CapTable.sim
#print axioms ProjectedCensusFV2CapTable.limit
#print axioms ProjectedCensusFV2CapTable.read_tick
#print axioms ProjectedCensusFV2CapTable.read_count
#print axioms ProjectedCensusFV2CapTable.enter
#print axioms ProjectedCensusFV2CapTable.capped
