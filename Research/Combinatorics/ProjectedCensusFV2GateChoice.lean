module
public import Research.Combinatorics.ProjectedCensusFV2GateActions

@[expose] public section
namespace ProjectedCensusFV2GateChoice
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

open ProjectedCensusFV2GateActions
open ProjectedCensusFV8 (wellFormed)

def tag : Gate → Bool
  | .constant _ => false
  | .binary .. => true

theorem action (d : α → Data) (g : α → Gate) (h : ∀ i, (g i).valid (d i).pad.length)
    (w : ∀ i, (g i).valid (2^(d i).b)) :
    Poly (fun i => before (d i) (g i)) (fun i => after (d i) (g i)) := by
  let src := fun i => before (d i) (g i)
  have r := (unpack (fun i => (d i).b) (fun i => (d i).pad) (fun i => (d i).acc)
    (fun i => gate (d i).b (g i) ++ (d i).rest) (ident src)).2.2.2
  have t := thenRun r (take 1 _)
  have e (i : α) : (gate (d i).b (g i) ++ (d i).rest).take 1 = [tag (g i)] := by
    cases g i <;> rfl
  simp only [e] at t
  refine thenRun (concat t (ident src)) (ProjectedCensusFV2Dispatch.casesOnTag convert fixed _ _ ?_)
  intro i
  have a := h i
  have b := w i
  unfold src before
  generalize g i = G at a b ⊢
  cases G with
  | constant v => exact Or.inr ⟨(d i,v),rfl,rfl⟩
  | binary j k p q r s =>
    exact Or.inl ⟨⟨d i,j,k,p,q,r,s,b.1,b.2,Nat.le_of_lt a.1,Nat.le_of_lt a.2⟩,rfl,rfl⟩

theorem valid (gs : List Gate) (n m : ℕ) (hw : wellFormed n gs) (le : n+gs.length ≤ m)
    (g : Gate) (h : g ∈ gs) : g.valid m := by
  induction gs generalizing n with
  | nil => simp at h
  | cons t ts ih =>
    rw [List.length_cons] at le
    rcases List.mem_cons.mp h with rfl | ht
    · have v := hw.1
      cases g with
      | constant _ => trivial
      | binary => simp only [Gate.valid] at v ⊢; omega
    · exact ih _ hw.2 (by omega) ht

end ProjectedCensusFV2GateChoice

#print axioms ProjectedCensusFV2GateChoice.tag
#print axioms ProjectedCensusFV2GateChoice.action
#print axioms ProjectedCensusFV2GateChoice.valid
