module
public import Research.Combinatorics.ProjectedCensusFV2GateWalk

public import Research.Combinatorics.ProjectedCensusFV2TupleClock
@[expose] public section
namespace ProjectedCensusFV2TapePrep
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

open ProjectedCensusFV2GateFrame
open ProjectedCensusFV8G (Verifier)
open ProjectedCensusFV2CircuitHeader (width cap header addresses)
open ProjectedCensusFV2GateActions

open ProjectedCensusFV2GateWalk
open ProjectedCensusFV2TupleClock (entry_length)

def startSize (s : Verifier) (d : ℕ) := (encodeNat s.gs.length ++ state s d 0).length

theorem bound (s : Verifier) (d j : ℕ) :
    (state s d j).length ≤ startSize s d + 2*(startSize s d*(2*startSize s d+8)) := by
  have a : (encode s d).length ≤ startSize s d := by
    unfold startSize state
    rw [List.length_append]
    exact (large _ _ _ _).trans (Nat.le_add_left _ _)
  have le := (codec s d []).2.1.trans a
  have g := (acc_le s.gs j).trans (ProjectedCensusFV2VerifiedEval.tape_length _ _ _ s.hw le)
  have t := g.trans (Nat.mul_le_mul_right _ (show s.gs.length ≤ startSize s d by omega))
  have r := rest_le s.gs (width s) j
  simp only [startSize,state,frame,List.length_append,entry_length,List.take_zero,
    List.flatMap_nil,List.length_nil,List.drop_zero] at t ⊢
  omega

theorem convertAll (s : α → Verifier) (d : α → ℕ) :
    Poly (fun i => encode (s i) (d i)) (fun i => (s i).gs.flatMap gateCode) := by
  let src := fun i => encode (s i) (d i)
  obtain ⟨_,_,g,w,_⟩ := header s d (ident src)
  have p := (addresses s d).2
  have init : Poly src (fun i => state (s i) (d i) 0) := by
    simp only [state,List.take_zero,List.flatMap_nil,List.drop_zero]
    exact pair (concat w (ident src)) (pair (constant _ []) p)
  have h := bounded (fun i => (s i).gs.length) (fun i => state (s i) (d i))
    (input+2*(input*(2*input+8))) (fun i j _ => bound _ _ _)
    (advance (α := {a : α × ℕ // a.2 < (s a.1).gs.length})
      (fun a => s a.val.1) (fun a => d a.val.1) (fun a => a.val.2) (fun a => a.property))
  have final := thenRun (concat g init) h
  simp only [state,List.take_length,List.drop_length,payload] at final
  exact (unpack _ _ _ _ final).2.2.1

theorem tape (s : α → Verifier) (d : α → ℕ) :
    Poly (fun i => encode (s i) (d i)) (fun i => ProjectedCensusFV2Evaluator.tape (s i).gs (s i).o) :=
  concat (convertAll s d) (concat (constant _ [false]) (addresses s d).1)

end ProjectedCensusFV2TapePrep

#print axioms ProjectedCensusFV2TapePrep.startSize
#print axioms ProjectedCensusFV2TapePrep.bound
#print axioms ProjectedCensusFV2TapePrep.convertAll
#print axioms ProjectedCensusFV2TapePrep.tape
