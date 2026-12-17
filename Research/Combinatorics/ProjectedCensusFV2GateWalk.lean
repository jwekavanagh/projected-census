module
public import Research.Combinatorics.ProjectedCensusFV2GateChoice

@[expose] public section
namespace ProjectedCensusFV2GateWalk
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

open ProjectedCensusFV2GateChoice (action valid)

def state (s : Verifier) (d j : ℕ) :=
  frame (width s) (encode s d) ((s.gs.take j).flatMap gateCode)
    (payload (width s) (s.gs.drop j))

theorem advance (s : α → Verifier) (d j : α → ℕ) (h : ∀ i, j i < (s i).gs.length) :
    Poly (fun i => state (s i) (d i) (j i)) (fun i => state (s i) (d i) (j i+1)) := by
  let g := fun i => (s i).gs[j i]'(h i)
  let a : α → Data := fun i => ⟨width (s i),encode (s i) (d i),
    ((s i).gs.take (j i)).flatMap gateCode,payload (width (s i)) ((s i).gs.drop (j i+1))⟩
  have e (i : α) : state (s i) (d i) (j i) = before (a i) (g i) := by
    rw [state,List.drop_eq_getElem_cons (h i),payload]
    rfl
  have t (i : α) : state (s i) (d i) (j i+1) = after (a i) (g i) := by
    rw [state,List.take_add_one,List.getElem?_eq_getElem (h i),Option.toList_some,
      List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    rfl
  simp only [e,t]
  exact action a g
    (fun i => valid _ _ _ (s i).hw (codec (s i) (d i) []).2.1 _ (List.getElem_mem (h i)))
    (fun i => valid _ _ _ (s i).hw (cap (s i)) _ (List.getElem_mem (h i)))

theorem rest_le (gs : List Gate) (b j : ℕ) :
    (payload b (gs.drop j)).length ≤ (payload b gs).length := by
  induction gs generalizing j with
  | nil => simp
  | cons g gs ih =>
    cases j with
    | zero => simp
    | succ j =>
      rw [List.drop_succ_cons,payload,List.length_append]
      exact (ih j).trans (Nat.le_add_left _ _)

theorem acc_le (gs : List Gate) (j : ℕ) :
    ((gs.take j).flatMap gateCode).length ≤ (gs.flatMap gateCode).length := by
  have h := congrArg (fun z : List Gate => (z.flatMap gateCode).length) (List.take_append_drop j gs)
  simp only [List.flatMap_append,List.length_append] at h
  omega

end ProjectedCensusFV2GateWalk

#print axioms ProjectedCensusFV2GateWalk.state
#print axioms ProjectedCensusFV2GateWalk.advance
#print axioms ProjectedCensusFV2GateWalk.rest_le
#print axioms ProjectedCensusFV2GateWalk.acc_le
