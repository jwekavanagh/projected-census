module
public import Research.Combinatorics.ProjectedCensusFV2Triple
public import Research.Combinatorics.ProjectedCensusFV2Inclusion

/-! Direct CNF certificate verifier. The initial stack is entry(formula) ++
assignment. The second stack receives the formula. The third holds unary
counters and escaped prefixes of the assignment during indexed reads. -/
@[expose] public section
namespace ProjectedCensusFV2Reader
open ProjectedCensusFV2Transducer ProjectedCensusFV2Triple ProjectedCensusFV2WireCodec
open ProjectedCensusFV2Envelope (entry)
open ProjectedCensusFV8 ProjectedCensusFV8C ProjectedCensusFV8D ProjectedCensusFV8G
open ProjectedCensusFV2Masks (indexed SAT formula_roundtrip)
open ProjectedCensusFV2Original (ValidWitness)

inductive PC where
  | raw | bit | reverse | vars | restore | count | clause | sep | size
  | lit (hit : Bool)
  | beginRead (hit : Bool)
  | seek (hit : Bool)
  | mark (hit : Bool)
  | sign (hit v : Bool)
  | rewind (hit : Bool)
  | undo (hit : Bool)
  | done
  deriving DecidableEq

def labels : List PC :=
  [.bit,.reverse,.vars,.restore,.count,.clause,.sep,.size,.done] ++
  [false,true].flatMap fun h => [.lit h,.beginRead h,.seek h,.mark h,
    .sign h false,.sign h true,.rewind h,.undo h]

theorem complete (p : PC) : p ∈ .raw::labels := by
  cases p <;> repeat' first | cases ‹Bool› | decide

def go (p : PC) (x y z : Action) : Option (Instr PC) := some (p,x,y,z,none)

def program : Code PC
  | .raw,some true,_,_ => go .bit .pop .stay .stay
  | .raw,some false,_,_ => go .reverse .pop .stay .stay
  | .bit,some b,_,_ => go .raw .pop .stay (.put b)
  | .reverse,_,_,some b => go .reverse .stay (.put b) .pop
  | .reverse,_,_,none => go .vars .stay .stay .stay
  | .vars,some b,some true,_ => go .vars .pop .pop (.put b)
  | .vars,none,some false,_ => go .restore .stay .pop .stay
  | .restore,_,_,some b => go .restore (.put b) .stay .pop
  | .restore,_,_,none => go .count .stay .stay .stay
  | .count,_,some true,_ => go .count .stay .pop (.put true)
  | .count,_,some false,_ => go .clause .stay .pop .stay
  | .clause,_,none,none => some (.done,.stay,.stay,.stay,some true)
  | .clause,_,_,some true => go .sep .stay .stay .pop
  | .sep,_,_,_ => go .size .stay .stay (.put false)
  | .size,_,some true,_ => go .size .stay .pop (.put true)
  | .size,_,some false,_ => go (.lit false) .stay .pop .stay
  | .lit h,_,_,some true => go (.beginRead h) .stay .stay .pop
  | .lit true,_,_,some false => go .clause .stay .stay .pop
  | .beginRead h,_,_,_ => go (.seek h) .stay .stay (.put false)
  | .seek h,some v,some true,_ => go (.mark h) .pop .pop (.put v)
  | .mark h,_,_,_ => go (.seek h) .stay .stay (.put true)
  | .seek h,some v,some false,_ => go (.sign h v) .stay .pop .stay
  | .sign h v,_,some b,_ => go (.rewind (h || v == b)) .stay .pop .stay
  | .rewind h,_,_,some true => go (.undo h) .stay .stay .pop
  | .rewind h,_,_,some false => go (.lit h) .stay .stay .pop
  | .undo h,_,_,some b => go (.rewind h) (.put b) .stay .pop
  | _,_,_,_ => none

def machine := ProjectedCensusFV2Triple.compile program .raw labels

def state (p : PC) (x y z : Word) : Frame PC := ⟨p,x,y,z,[]⟩

def rank (s : Frame PC) : ℕ :=
  let X := s.x.length
  let Y := s.y.length
  let Z := s.z.length
  20*Y + (match s.pc with
    | .raw | .bit => 50*X+22*Z+12
    | .reverse => 22*Z+10
    | .vars => 4*Z+8
    | .restore => 4*Z+7
    | .sep | .beginRead _ | .mark _ => 4*Z+9
    | .seek _ | .size => 4*Z+4
    | .done => 0
    | _ => 4*Z+6)

theorem decrease (s t : Frame PC) (h : step program s = some t) : rank t < rank s := by
  obtain ⟨p,x,y,z,out⟩ := s
  simp only [step] at h
  unfold program at h
  split at h <;> simp only [go,Option.map_none,Option.map_some,Option.some.injEq] at h <;>
    first | contradiction | subst t
  all_goals
    simp only [rank,ProjectedCensusFV2Triple.modify,List.length_cons,List.length_tail]
    try omega
  all_goals
    simp only [List.head?_eq_some_iff] at *
    repeat' obtain ⟨_,rfl⟩ := ‹∃ _, _›
    simp only [List.length_cons]
    omega

def endState (s : Frame PC) : Frame PC :=
  (fun u => (step program u).getD u)^[rank s] s

theorem stopped (s : Frame PC) (n : ℕ) (h : rank s ≤ n) :
    step program ((fun u => (step program u).getD u)^[n] s) = none := by
  induction n generalizing s with
  | zero =>
    cases e : step program s with
    | none => exact e
    | some t => have := decrease _ _ e; omega
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    cases e : step program s with
    | none =>
      have fixed : (fun u => (step program u).getD u) s = s := by simp [e]
      change step program ((fun u => (step program u).getD u)^[n] s) = none
      rw [Function.iterate_fixed (f := fun u => (step program u).getD u) fixed n]
      exact e
    | some t =>
      have := decrease _ _ e
      exact ih t (by omega)

theorem at_budget (s : Frame PC) (n : ℕ) (le : rank s ≤ n) :
    (fun u => (step program u).getD u)^[n] s = endState s := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.add_comm,Function.iterate_add_apply]
  exact Function.iterate_fixed (by simp [stopped s _ le_rfl]) a

def Yes (s : Frame PC) := (endState s).out.reverse = [true]

theorem forward {s t : Frame PC} (h : step program s = some t) : Yes s ↔ Yes t := by
  have e : endState s = endState t := by
    rw [← at_budget s (rank s+1) (by omega),Function.iterate_succ_apply,h]
    exact at_budget t _ (decrease _ _ h).le
  rw [Yes,Yes,e]

theorem terminal {s : Frame PC} (h : step program s = none) : Yes s ↔ s.out.reverse = [true] := by
  have fixed : (fun u => (step program u).getD u) s = s := by simp [h]
  rw [Yes,endState,Function.iterate_fixed (f := fun u => (step program u).getD u) fixed]

theorem reject {p : PC} {x y z : Word} (h : step program (state p x y z) = none) :
    ¬ Yes (state p x y z) := by rw [terminal h]; simp [state]

end ProjectedCensusFV2Reader

#print axioms ProjectedCensusFV2Reader.labels
#print axioms ProjectedCensusFV2Reader.complete
#print axioms ProjectedCensusFV2Reader.go
#print axioms ProjectedCensusFV2Reader.program
#print axioms ProjectedCensusFV2Reader.machine
#print axioms ProjectedCensusFV2Reader.state
#print axioms ProjectedCensusFV2Reader.rank
#print axioms ProjectedCensusFV2Reader.decrease
#print axioms ProjectedCensusFV2Reader.endState
#print axioms ProjectedCensusFV2Reader.stopped
#print axioms ProjectedCensusFV2Reader.at_budget
#print axioms ProjectedCensusFV2Reader.Yes
#print axioms ProjectedCensusFV2Reader.forward
#print axioms ProjectedCensusFV2Reader.terminal
#print axioms ProjectedCensusFV2Reader.reject
