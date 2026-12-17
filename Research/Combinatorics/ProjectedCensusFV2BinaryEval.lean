module
public import Research.Combinatorics.ProjectedCensusFV2TapePrep

@[expose] public section
namespace ProjectedCensusFV2BinaryEval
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

open ProjectedCensusFV2Evaluator (load tape machine)
open ProjectedCensusFV2VerifiedEval (machine_spec load_length)
open ProjectedCensusFV8G (acceptB acceptB_spec)
open ProjectedCensusFV8G (Accept)

theorem entry_load (w t : Word) : entry w ++ t = load w t := by
  induction w with
  | nil => rfl
  | cons b w ih => exact congrArg (fun y => true::b::y) ih

theorem gates (gs : List Gate) : gs.length ≤ (gs.flatMap gateCode).length := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    have le : 1 ≤ (gateCode g).length := by cases g <;> simp [gateCode]
    rw [List.length_cons,List.flatMap_cons,List.length_append]
    omega

def request (s : Verifier) (d : ℕ) (w : Word) := entry (encode s d) ++ w

theorem runEval (s : α → Verifier) (d : α → ℕ) (w : α → Word) (hw : ∀ i, (w i).length = (s i).n) :
    Poly (fun i => request (s i) (d i) (w i))
      (fun i => [acceptB (s i).n (s i).o (s i).gs (w i)]) := by
  let code := fun i => encode (s i) (d i)
  have u := pair (second code w) (thenRun (first code w) (ProjectedCensusFV2TapePrep.tape s d))
  simp only [entry_load] at u
  simp only [request,entry_load]
  refine thenRun u ⟨3*input+2+input*(6*input+12)+input+1,_,_,machine,fun i => ?_⟩
  apply machine_spec (s i) (w i) (hw i) (ProjectedCensusFV2Evaluator.input (s i) (w i)).length
  rw [ProjectedCensusFV2Evaluator.input,load_length,tape,List.length_append,hw]
  have := gates (s i).gs
  omega

theorem external :
    ∃ p : Bound, ∃ q k, ∃ M : Table q k, ∀ (s : Verifier) (d : ℕ) (w : Word), w.length = s.n →
      let z := request s d w
      Halted M (p.val z.length) z ∧ result M (p.val z.length) z = [acceptB s.n s.o s.gs w] ∧
      (result M (p.val z.length) z = [true] ↔ Accept s.n s.o s.gs w) := by
  obtain ⟨p,q,k,M,h⟩ := runEval (α := {i : Verifier × ℕ × Word // i.2.2.length = i.1.n})
    (fun i => i.val.1) (fun i => i.val.2.1) (fun i => i.val.2.2) (fun i => i.property)
  refine ⟨p,q,k,M,fun s d w hw => ?_⟩
  obtain ⟨ok,e⟩ := h ⟨(s,d,w),hw⟩
  refine ⟨ok,e,?_⟩
  dsimp only at e ⊢
  simp only [e,List.cons.injEq,and_true,acceptB_spec]

end ProjectedCensusFV2BinaryEval

#print axioms ProjectedCensusFV2BinaryEval.entry_load
#print axioms ProjectedCensusFV2BinaryEval.gates
#print axioms ProjectedCensusFV2BinaryEval.request
#print axioms ProjectedCensusFV2BinaryEval.runEval
#print axioms ProjectedCensusFV2BinaryEval.external
