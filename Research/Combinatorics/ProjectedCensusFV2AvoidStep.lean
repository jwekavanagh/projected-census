module
public import Research.Combinatorics.ProjectedCensusFV2Avoid

@[expose] public section
namespace ProjectedCensusFV2AvoidStep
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
open ProjectedCensusFV2ListScan (pack strip data emit)
open ProjectedCensusFV2ListEmit (each loop mapWords mapBits)
open ProjectedCensusFV2UnaryEq (branch)
open ProjectedCensusFV2WordOps
open ProjectedCensusFV2Selector (Reduction Selects evaluate)
open ProjectedCensusFV2Choice (PolyBinary)
open ProjectedCensusFV2Vote

open ProjectedCensusFV2Avoid (keep bit matchesBit path)
open ProjectedCensusFV2TruthTable (firstBit first_eq)

theorem matchTime (b : Bool) (w : α → Word) :
    Poly w (fun i => [matchesBit b (w i)]) := by
  have u : Time 1 (firstBit false) :=
    ProjectedCensusFV2Stream.linear _ _ _ [false,true] (by intro i; cases i <;> decide)
  have e := applyTime w u
  simp only [first_eq] at e
  cases b with
  | false => simpa [matchesBit] using negate e
  | true => simpa [matchesBit] using e

theorem keepTime (l : α → List Word) (b : Bool) (h : Poly x (fun i => serialize (l i))) :
    Poly x (fun i => serialize (keep b (l i))) := by
  have f := filtered l (fun _ => matchesBit b) h
    (thenRun (element x) (matchTime b _))
  exact mapWords _ (fun _ => List.tail) f
    (thenRun (element x) (ProjectedCensusFV2SkipBits.tail _))

def state (p : Word × List Word) := entry p.1 ++ serialize p.2

theorem advance (p : α → Word × List Word) :
    Poly (fun i => state (p i)) (fun i => state (ProjectedCensusFV2Avoid.next (p i))) := by
  let l := fun i => (p i).2
  let z := fun i => (p i).1
  have a := first z (fun i => serialize (l i))
  have h := second z (fun i => serialize (l i))
  have t := keepTime l true h
  have f := keepTime l false h
  have b := below (ProjectedCensusFV2ListScan.length _ t) (ProjectedCensusFV2ListScan.length _ f)
  have u := conditional b t f
  have e (i : α) : serialize (keep (bit (l i)) (l i)) =
      if bit (l i) then serialize (keep true (l i)) else serialize (keep false (l i)) := by
    cases bit (l i) <;> rfl
  unfold state ProjectedCensusFV2Avoid.next
  change Poly (fun i => state (p i)) (fun i => entry (z i ++ [bit (l i)]) ++ serialize (keep (bit (l i)) (l i)))
  simp only [e]
  exact pair (concat a b) u

end ProjectedCensusFV2AvoidStep

#print axioms ProjectedCensusFV2AvoidStep.matchTime
#print axioms ProjectedCensusFV2AvoidStep.keepTime
#print axioms ProjectedCensusFV2AvoidStep.state
#print axioms ProjectedCensusFV2AvoidStep.advance
