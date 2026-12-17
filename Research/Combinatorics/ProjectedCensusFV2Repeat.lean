module
public import Research.Combinatorics.ProjectedCensusFV2Composition

/-! Loop over a unary counter and an explicit intermediate word. The
controller states load, test, clear, refill and emit. All subroutine states
and work stacks are reused, independent of the repetition count. -/
@[expose] public section
namespace ProjectedCensusFV2Repeat
open ProjectedCensusFV2Transducer ProjectedCensusFV2WireCodec
open ProjectedCensusFV2Splice
variable {q k : ℕ} (M : Table q k)

abbrev Ports (k : ℕ) := Bank (width k 0) Cell
abbrev Op (q k : ℕ) := Answer (5+q) (width k 0)
def slot (q : ℕ) (i : Fin 5) : Fin (5+q+1) := Fin.castAdd (q+1) i
def inner (i : Fin (q+1)) : Fin (5+q+1) := Fin.natAdd 5 i
def work (t : Ports k) (j : Fin (k+1)) := t (left 0 j)
def counter (t : Ports k) := t (mid k 0)
def buffer (t : Ports k) := t (right k (0 : Fin 1))

def patches (f : Bank k Patch) (c z : Patch) := merge f c (fun _ : Fin 1 => z)
def idle (t : Ports k) (i : Fin (k+1)) := keep (work t i)
def pop (t : Ports k) (i : Fin (k+1)) : Patch :=
  if i = 0 then (none,none) else idle t i

def control (q : ℕ) (i : Fin 5) (t : Ports k) : Op q k :=
  match i with
  | 0 => (work t 0).map fun b =>
    (slot q (if b then 0 else 1),patches (pop t)
      (write (if b then some true else none) (counter t)) (keep (buffer t)),none)
  | 1 =>
    match counter t with
    | none => some (slot q 4,keep ∘ t,none)
    | some _ => some (inner 0,patches (idle t) (none,none) (keep (buffer t)),none)
  | 2 =>
    if ∀ j, work t j = none then some (slot q 3,keep ∘ t,none)
    else some (slot q 2,patches (fun _ => (none,none)) (keep (counter t)) (keep (buffer t)),none)
  | 3 =>
    match buffer t with
    | none => some (slot q 1,keep ∘ t,none)
    | some b => some (slot q 3,patches
        (fun j => write (if j = 0 then some b else none) (work t j)) (keep (counter t)) (none,none),none)
  | 4 => (work t 0).map fun b =>
      (slot q 4,patches (pop t) (keep (counter t)) (keep (buffer t)),some b)

def invoke (i : Fin (q+1)) (t : Ports k) : Op q k :=
  match M i (work t) with
  | none => some (slot q 2,keep ∘ t,none)
  | some (j,f,b) => some (inner j,patches f (keep (counter t)) (write b (buffer t)),none)

def repeatTable : Table (5+q) (width k 0) :=
  Fin.addCases (m := 5) (n := q+1) (motive := fun _ => Ports k → Op q k) (control q) (invoke M)

theorem ctrl (i : Fin 5) : repeatTable M (slot q i) = control (k := k) q i := by
  simp [repeatTable,slot]

theorem sub (i : Fin (q+1)) : repeatTable M (inner i) = invoke M i := by
  simp [repeatTable,inner]

def tapes (ts : Stacks k) (c z : Word) := merge ts c (fun _ : Fin 1 => z)

def config (q : ℕ) (i : Fin 5) (ts : Stacks k) (c z v : Word) :
    State (5+q) (width k 0) := ⟨slot q i,tapes ts c z,v⟩

def loaded (k : ℕ) (x : Word) : Stacks k := fun i => if i = 0 then x else []

def ready (q k : ℕ) (x c : Word) := config q 1 (loaded k x) c [] []

def inside (c : Word) (s : State q k) : State (5+q) (width k 0) :=
  ⟨inner s.label,tapes s.tapes c s.rev,[]⟩

end ProjectedCensusFV2Repeat

#print axioms ProjectedCensusFV2Repeat.slot
#print axioms ProjectedCensusFV2Repeat.inner
#print axioms ProjectedCensusFV2Repeat.work
#print axioms ProjectedCensusFV2Repeat.counter
#print axioms ProjectedCensusFV2Repeat.buffer
#print axioms ProjectedCensusFV2Repeat.patches
#print axioms ProjectedCensusFV2Repeat.idle
#print axioms ProjectedCensusFV2Repeat.pop
#print axioms ProjectedCensusFV2Repeat.control
#print axioms ProjectedCensusFV2Repeat.invoke
#print axioms ProjectedCensusFV2Repeat.repeatTable
#print axioms ProjectedCensusFV2Repeat.ctrl
#print axioms ProjectedCensusFV2Repeat.sub
#print axioms ProjectedCensusFV2Repeat.tapes
#print axioms ProjectedCensusFV2Repeat.config
#print axioms ProjectedCensusFV2Repeat.loaded
#print axioms ProjectedCensusFV2Repeat.ready
#print axioms ProjectedCensusFV2Repeat.inside
