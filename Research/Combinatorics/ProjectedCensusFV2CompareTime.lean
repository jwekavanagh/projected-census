module
public import Research.Combinatorics.ProjectedCensusFV2TupleQueries

@[expose] public section
namespace ProjectedCensusFV2CompareTime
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

open ProjectedCensusFV2TupleClock (comparator Costed output_eq)
open ProjectedCensusFV2Bridge (Inputs coordinates answer)
open ProjectedCensusFV2FieldWire (word FieldTime)
open ProjectedCensusFV2Exact (digit bit)
variable {q k B : ℕ} {M : Table q k}

theorem call (h : Costed M B) (l : α → Inputs) :
    Poly (fun i => serialize (l i)) (fun i => List.ofFn (comparator M B (l i))) := by
  refine ⟨(2*(input+2))^B,_,_,M,fun i => ?_⟩
  have le := ProjectedCensusFV2Envelope.clock_one B (serialize (l i)).length
  obtain ⟨ok,e⟩ := stable M _ _ _ (h (l i)).1 le
  exact ⟨ok,e.trans (output_eq M B h (l i)).symm⟩

theorem response (h : Costed M B) (l : α → Inputs) (n : α → ℕ)
    (hn : ∀ i, (l i).length = n i) (hl : Poly x (fun i => serialize (l i))) :
    FieldTime (b := n) x (fun i => coordinates (n i) (answer (comparator M B)) (l i)) := by
  have e (m : ℕ) (xs : Inputs) (eq : xs.length = m) :
      word (coordinates m (answer (comparator M B)) xs) = List.ofFn (comparator M B xs) := by
    subst m
    unfold word
    apply congrArg List.ofFn
    funext j
    have d : ∀ b, bit (digit b) = b := by decide
    simp [coordinates,answer,d,j.isLt]
  simp only [FieldTime,fun i => e _ _ (hn i)]
  exact thenRun hl (call h l)

end ProjectedCensusFV2CompareTime

#print axioms ProjectedCensusFV2CompareTime.call
#print axioms ProjectedCensusFV2CompareTime.response
