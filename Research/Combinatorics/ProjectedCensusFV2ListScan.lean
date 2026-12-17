module
public import Research.Combinatorics.ProjectedCensusFV2UnaryEq

public import Research.Combinatorics.ProjectedCensusFV2GateFrame
@[expose] public section
namespace ProjectedCensusFV2ListScan
open ProjectedCensusFV2Triple ProjectedCensusFV2WireCodec ProjectedCensusFV2Time
open ProjectedCensusFV2Transducer
open ProjectedCensusFV2Envelope (Bound num input entry)
open ProjectedCensusFV2PolyLoop
open ProjectedCensusFV8C (encodeNat)
open ProjectedCensusFV8F (msbValue)
open ProjectedCensusFV2Stream (scan)
open ProjectedCensusFV2PairPoly
open ProjectedCensusFV8G (word word_length word_value)
variable {α : Type} {x : α → Word}
open ProjectedCensusFV2UnaryParts (pieces)
open ProjectedCensusFV2SkipBits (plus)
open ProjectedCensusFV2Envelope (serialize reply_count)
open ProjectedCensusFV2RangeLoop (Index params row generate)
open ProjectedCensusFV2UnaryMath (params_spec)

def count : Fin 3 → Bool → Fin 3 × Cell
  | 0,b => (1,some b)
  | 1,true => (2,none)
  | 1,false => (0,none)
  | 2,_ => (1,none)

def read := scan count (fun _ => none)

theorem skip (w z : Word) : read 1 (entry w ++ z) = read 0 z := by
  induction w with
  | nil => rfl
  | cons b w ih => exact ih

theorem count_eq (l : List Word) : read 0 (serialize l) = encodeNat l.length := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    rw [List.length_cons,encodeNat,List.replicate_succ,List.cons_append]
    exact congrArg (List.cons true) ((skip w _).trans ih)

theorem length (l : α → List Word) (h : Poly x (fun i => serialize (l i))) :
    Poly x (fun i => encodeNat (l i).length) := by
  have t : Time 1 (read 0) := ProjectedCensusFV2Stream.linear _ _ _ [0,1,2]
    (by intro i; fin_cases i <;> decide)
  simpa only [count_eq] using thenRun h (applyTime _ t)

def emit (w : Word) := true :: entry w
def data (l : List Word) := l.flatMap emit

theorem codec (l : List Word) : serialize l = data l ++ [false] := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    rw [serialize,ih]
    simp [data,emit]

def delay (p : Cell) (b : Bool) := (some b,p)

theorem delayed (w : Word) (b : Bool) :
    scan delay (fun _ => none) (some b) (w ++ [false]) = b::w := by
  induction w generalizing b with
  | nil => rfl
  | cons a w ih => exact congrArg (List.cons b) (ih a)

theorem strip (l : α → List Word) (h : Poly x (fun i => serialize (l i))) :
    Poly x (fun i => data (l i)) := by
  have t := ProjectedCensusFV2Stream.linear delay (fun _ => none) none
    [none,some true,some false] (by intro i; cases i with
      | none => simp
      | some b => cases b <;> simp)
  have e (z : List Word) : scan delay (fun _ => none) none (serialize z) = data z := by
    rw [codec]
    cases data z with
    | nil => rfl
    | cons b w => exact delayed w b
  simpa only [e] using thenRun h (applyTime _ t)

theorem pack (l : α → List Word) (h : Poly x (fun i => data (l i))) :
    Poly x (fun i => serialize (l i)) := by
  simp only [codec]
  exact concat h (constant _ [false])

end ProjectedCensusFV2ListScan

#print axioms ProjectedCensusFV2ListScan.count
#print axioms ProjectedCensusFV2ListScan.read
#print axioms ProjectedCensusFV2ListScan.skip
#print axioms ProjectedCensusFV2ListScan.count_eq
#print axioms ProjectedCensusFV2ListScan.length
#print axioms ProjectedCensusFV2ListScan.emit
#print axioms ProjectedCensusFV2ListScan.data
#print axioms ProjectedCensusFV2ListScan.codec
#print axioms ProjectedCensusFV2ListScan.delay
#print axioms ProjectedCensusFV2ListScan.delayed
#print axioms ProjectedCensusFV2ListScan.strip
#print axioms ProjectedCensusFV2ListScan.pack
