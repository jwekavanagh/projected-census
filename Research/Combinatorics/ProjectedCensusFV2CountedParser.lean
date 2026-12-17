module
public import Research.Combinatorics.ProjectedCensusFV2LiftWitnessTime

@[expose] public section
namespace ProjectedCensusFV2CountedParser
open ProjectedCensusFV2Triple ProjectedCensusFV2WireCodec ProjectedCensusFV2Time
open ProjectedCensusFV2Transducer
open ProjectedCensusFV2Envelope (Bound num input entry)
open ProjectedCensusFV2PolyLoop
open ProjectedCensusFV8C (encodeNat)
open ProjectedCensusFV8F (msbValue)
open ProjectedCensusFV2Stream (scan)
open ProjectedCensusFV2PairPoly
open ProjectedCensusFV8G (word_length word_value)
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
open ProjectedCensusFV2TupleClock (entry_length)
open ProjectedCensusFV2BitTab
open ProjectedCensusFV8 (Gate)
open ProjectedCensusFV8D (encodeCNF encodeClauses encodeLits gateCNF gatesCNF circuitCNF)
open ProjectedCensusFV2Evaluator (gateCode)
open ProjectedCensusFV2SkipBits (tail drop)
open ProjectedCensusFV2GateFrame (take)
open ProjectedCensusFV2Dispatch (casesOnTag)
open ProjectedCensusFV8D (CNF Clause)
open ProjectedCensusFV2GatePop (Bin bin truth tape)

open ProjectedCensusFV8C (Row parityExpr rowExpr xorE compile_length)
open ProjectedCensusFV8C (size)
open ProjectedCensusFV2MaskTime (codes)
open ProjectedCensusFV2ConvolutionTime (diff)

open ProjectedCensusFV8C (Expr batch outputWires andE orE)
open ProjectedCensusFV2AffineWire (rows)
open ProjectedCensusFV2TupleQueries (listRange)
variable {e f : α → Expr} {n k : α → ℕ} {l : α → List Expr}
open ProjectedCensusFV2ExpressionTime (ET move literal variableTime combine affine)
open ProjectedCensusFV2ExpressionList (pick mass before Family shift before_next prefixTime massTime)

variable {β : Type} {enc : β → Word}

def Split (enc : β → Word) :=
  Poly (fun p : β × Word => enc p.1 ++ p.2) (fun p => entry (enc p.1) ++ p.2)

def stream (enc : β → Word) (l : List β) (w : Word) := l.flatMap enc ++ w

theorem suffix (h : Split enc) (l : α → List β) (w : α → Word) (n : α → ℕ)
    (le : ∀ i, n i ≤ (l i).length) :
    Poly (fun i => encodeNat (n i) ++ stream enc (l i) (w i))
      (fun i => stream enc ((l i).drop (n i)) (w i)) := by
  have u := bounded n (fun i j => stream enc ((l i).drop j) (w i)) input
    (by
      intro i j _
      change _ ≤ (encodeNat (n i) ++ stream enc ((l i).drop 0) (w i)).length
      rw [List.drop_zero,List.length_append]
      have e := congrArg (fun z => (z.flatMap enc).length) (List.take_append_drop j (l i))
      simp only [stream,List.flatMap_append,List.length_append] at e ⊢
      omega)
    (by
      have lt (a : Index n) : a.val.2 < (l a.val.1).length := a.property.trans_le (le _)
      let g := fun a : Index n => (l a.val.1)[a.val.2]'(lt a)
      let t := fun a : Index n => stream enc ((l a.val.1).drop (a.val.2+1)) (w a.val.1)
      have e (a : Index n) : stream enc ((l a.val.1).drop a.val.2) (w a.val.1) =
          enc (g a) ++ t a := by
        rw [List.drop_eq_getElem_cons (lt a)]
        simp only [stream,List.flatMap_cons,List.append_assoc]
        rfl
      simp only [e]
      exact thenRun (reindex h (fun a => (g a,t a))) (second _ _))
  simpa only [List.drop_zero] using u

theorem access (h : Split enc) (l : α → List β) (w : α → Word) (n : α → ℕ)
    (lt : ∀ i, n i < (l i).length) (hl : Poly x (fun i => stream enc (l i) (w i)))
    (hn : NatTime x n) :
    Poly x (fun i => enc ((l i)[n i]'(lt i))) := by
  let g := fun i => (l i)[n i]'(lt i)
  let t := fun i => stream enc ((l i).drop (n i+1)) (w i)
  have e (i : α) : stream enc ((l i).drop (n i)) (w i) = enc (g i) ++ t i := by
    rw [List.drop_eq_getElem_cons (lt i)]
    simp only [stream,List.flatMap_cons,List.append_assoc]
    rfl
  have u := thenRun (concat hn hl) (suffix h l w n (fun i => (lt i).le))
  simp only [e] at u
  exact thenRun (thenRun u (reindex h (fun i => (g i,t i)))) (first _ _)

end ProjectedCensusFV2CountedParser

#print axioms ProjectedCensusFV2CountedParser.Split
#print axioms ProjectedCensusFV2CountedParser.stream
#print axioms ProjectedCensusFV2CountedParser.suffix
#print axioms ProjectedCensusFV2CountedParser.access
