module
public import Research.Combinatorics.ProjectedCensusFV2CircuitHeader

public import Research.Combinatorics.ProjectedCensusFV2Dispatch
public import Research.Combinatorics.ProjectedCensusFV2VerifiedEval
@[expose] public section
namespace ProjectedCensusFV2GateFrame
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
open ProjectedCensusFV8 (Gate)
open ProjectedCensusFV2Evaluator (gateCode)
open ProjectedCensusFV2SkipBits (tail afterWord)
open ProjectedCensusFV2UnaryParts (pieces wire)

def readOne (p b : Bool) : Bool × Cell := (false,if p then some b else none)

theorem stop (y : Word) : scan readOne (fun _ => none) false y = [] := by
  induction y with
  | nil => rfl
  | cons b y ih => exact ih

theorem take (n : ℕ) (y : α → Word) : Poly y (fun i => (y i).take n) := by
  induction n generalizing y with
  | zero => exact constant y []
  | succ n ih =>
    have head (z : Word) : scan readOne (fun _ => none) true z = z.take 1 := by
      cases z with
      | nil => rfl
      | cons b z => exact congrArg (List.cons b) (stop z)
    have a := applyTime y (ProjectedCensusFV2Stream.linear readOne (fun _ => none)
      true [true,false] (by intro b; cases b <;> simp))
    simp only [head] at a
    have e (z : Word) : z.take (n+1) = z.take 1 ++ z.tail.take n := by cases z <;> simp
    simp only [e]
    exact concat a (thenRun (tail y) (ih _))

def frame (b : ℕ) (pad acc rest : Word) :=
  entry (encodeNat b ++ pad) ++ (entry acc ++ rest)

theorem large (b : ℕ) (pad acc rest : Word) :
    pad.length ≤ (frame b pad acc rest).length := by
  have len (z : Word) : z.length ≤ (entry z).length := by
    induction z <;> simp [entry]; omega
  have := len (encodeNat b ++ pad)
  rw [List.length_append] at this
  rw [frame,List.length_append]
  omega

theorem unpack (b : α → ℕ) (pad acc rest : α → Word)
    (h : Poly x (fun i => frame (b i) (pad i) (acc i) (rest i))) :
    Poly x (fun i => encodeNat (b i) ++ pad i) ∧ Poly x (fun i => encodeNat (b i)) ∧
    Poly x acc ∧ Poly x rest := by
  have a := thenRun h (first _ _)
  have c := thenRun h (second _ _)
  exact ⟨a,(pieces b pad a).1,thenRun c (first _ _),thenRun c (second _ _)⟩

end ProjectedCensusFV2GateFrame

#print axioms ProjectedCensusFV2GateFrame.readOne
#print axioms ProjectedCensusFV2GateFrame.stop
#print axioms ProjectedCensusFV2GateFrame.take
#print axioms ProjectedCensusFV2GateFrame.frame
#print axioms ProjectedCensusFV2GateFrame.large
#print axioms ProjectedCensusFV2GateFrame.unpack
