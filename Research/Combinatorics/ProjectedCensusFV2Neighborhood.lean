module
public import Research.Combinatorics.ProjectedCensusFV2Time

@[expose] public section
namespace ProjectedCensusFV2Neighborhood
open ProjectedCensusFV2WireCodec ProjectedCensusFV2Transducer
variable {q k : ℕ}

/-- The only accepting output is the singleton true. Once two bits have
been emitted, appending further bits cannot restore acceptance. -/
def mark : Word → Cell
  | [] => none
  | [true] => some true
  | _ => some false

def update : Cell → Cell → Cell
  | none,z => z
  | some b,none => some b
  | some _,some _ => some false

theorem update_mark (b : Cell) (w : Word) : mark (push b w) = update b (mark w) := by
  cases b with
  | none => rfl
  | some b =>
    cases w with
    | nil => cases b <;> rfl
    | cons a w => cases b <;> cases a <;> cases w <;> rfl

theorem accept_mark (w : Word) : mark w = some true ↔ w.reverse = [true] := by
  have e : w.reverse = [true] ↔ w = [true] :=
    ⟨fun h => by simpa using congrArg List.reverse h,fun h => by rw [h]; rfl⟩
  rw [e]
  match w with
  | [] | [false] | [true] | _::_::_ => simp [mark]

abbrev Symbol (q k : ℕ) := Fin (q+1) × Cell × (Fin (k+1) → Cell)

def observe (s : State q k) (j : ℕ) : Symbol q k :=
  (s.label,mark s.rev,fun i => (s.tapes i)[j]?)

def writeAt (p : Patch) (a b : Bool) (prev cur nxt : Cell) : Cell :=
  match p with
  | (none,none) => nxt
  | (some u,none) | (none,some u) => if a then some u else cur
  | (some u,some v) => if a then some u else if b then some v else prev

theorem shifted (p : Patch) (w : Word) (j : ℕ) :
    (push p.1 (push p.2 w.tail))[j]? =
      writeAt p (decide (j = 0)) (decide (j = 1)) w[j-1]? w[j]? w[j+1]? := by
  obtain ⟨a,b⟩ := p
  match j with
  | 0 | 1 | _+2 => cases a <;> cases b <;> cases w <;> rfl

def localStep (M : Table q k) (a b : Bool) (top prev cur nxt : Symbol q k) : Symbol q k :=
  match M top.1 top.2.2 with
  | none => cur
  | some (l,f,e) =>
    (l,update e top.2.1,fun i => writeAt (f i) a b (prev.2.2 i) (cur.2.2 i) (nxt.2.2 i))

theorem local_spec (M : Table q k) (s : State q k) (j : ℕ) :
    observe (run M 1 s) j =
      localStep M (decide (j = 0)) (decide (j = 1))
        (observe s 0) (observe s (j-1)) (observe s j) (observe s (j+1)) := by
  have zero (w : Word) : w[0]? = w.head? := by cases w <;> rfl
  simp only [run,tick,observe,localStep,zero]
  cases M s.label (fun i => (s.tapes i).head?) with
  | none => rfl
  | some op =>
    obtain ⟨l,f,e⟩ := op
    simp only [Option.map_some,update_mark,shifted]


end ProjectedCensusFV2Neighborhood

#print axioms ProjectedCensusFV2Neighborhood.mark
#print axioms ProjectedCensusFV2Neighborhood.update
#print axioms ProjectedCensusFV2Neighborhood.update_mark
#print axioms ProjectedCensusFV2Neighborhood.accept_mark
#print axioms ProjectedCensusFV2Neighborhood.observe
#print axioms ProjectedCensusFV2Neighborhood.writeAt
#print axioms ProjectedCensusFV2Neighborhood.shifted
#print axioms ProjectedCensusFV2Neighborhood.localStep
#print axioms ProjectedCensusFV2Neighborhood.local_spec
