module
public import Research.Combinatorics.ProjectedCensusFV2TraceProgram

@[expose] public section
namespace ProjectedCensusFV2ReverseTrace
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
open ProjectedCensusFV2Envelope (parseList parseEntry reply_roundtrip clock clock_transfer exponent)
open ProjectedCensusFV2WireAPI (adapt readReply)
open ProjectedCensusFV8G (Verifier)
open ProjectedCensusFV2Envelope (interfaceSize)
open ProjectedCensusFV2Fallback (cnfSize)
open ProjectedCensusFV2Original (budget toCNF extent extent_spec verifier initial_bound)
open ProjectedCensusFV2WireAPI (linearSize)
open ProjectedCensusFV8D (CNF)
open ProjectedCensusFV2GateClauses (FormTime)
variable {q k a A : ℕ} {M : Table q k} {m d : α → ℕ} {cs : α → CNF}
open ProjectedCensusFV2EnumerationCall (Ready call)
open ProjectedCensusFV2AffineWire (rows)
open ProjectedCensusFV2ShortenTime (program fields)
open ProjectedCensusFV2UnaryMath (mul)
open ProjectedCensusFV8C (Row)
open ProjectedCensusFV8G (smallQuery largeQuery gCap bCap)
open ProjectedCensusFV2Fallback (small_size cutoff_size)
variable {s : α → Verifier} {rs : α → List Row} {b c : α → ℕ}
open ProjectedCensusFV2CensusCall (Stage oracle Fits)
open ProjectedCensusFV2ExpressionEval (accept)
open ProjectedCensusFV2TupleQueries (listRange)
open ProjectedCensusFV8G (acceptB replyWords smallCandidates smallScan)
open ProjectedCensusFV8E (firstAccepted)
open ProjectedCensusFV8 (readWire)
open ProjectedCensusFV8F (bitsAt bits_length)
open ProjectedCensusFV2EveryTime (inputs)
variable {w : α → Word} {l : α → List Word} {n j : α → ℕ}
open ProjectedCensusFV8G (valueAt projectedSet projected_mem tuple_length decodeReply extractRecords recordsFor)
open ProjectedCensusFV8F (projectedValues msb_range)
open ProjectedCensusFV8E (recordOK recordOK_spec retainRecords)
open ProjectedCensusFV2SmallCensus (slice)
open ProjectedCensusFV2UnaryEq (equal)
open ProjectedCensusFV2CoeffTime (leTime)
open ProjectedCensusFV2BinaryInteger (binary)
variable {p K : α → ℕ} {S : α → Finset ℕ}
open ProjectedCensusFV2IncidenceTime (mask cardinal)
open ProjectedCensusFV2ProjectedRecord (time)
open ProjectedCensusFV2RecordCensus (records)
open ProjectedCensusFV8B (bestLabel selectLabel hitCount removeHits chosen remaining roundBudget)
open ProjectedCensusFV8G (incidence selectRecords)
open ProjectedCensusFV2IterationData (iterate fields context)
open ProjectedCensusFV2ConvolutionTime (diff)
open ProjectedCensusFV2MatrixTime (IT)
variable {R : α → ℕ} {U : (i : α) → Finset (Fin (R i))} {z : (i : α) → Fin (R i)}
open ProjectedCensusFV2GreedyMask (flags Flags get sizeTime)
variable {L : α → List (Finset ℕ)} {V : (i : α) → Finset (Fin (L i).length)}
variable {y : (i : α) → Fin (K i)}
open ProjectedCensusFV8G (selectedFor pairsFor selectedPairs Pair)
open ProjectedCensusFV2InverseRowsTime (pairs tag)
open ProjectedCensusFV2Inverse (scale width family)
open ProjectedCensusFV2Uniform (tables)
open ProjectedCensusFV2Fallback (dataFor census_bounds)
open ProjectedCensusFV2RawTime (widthTime)
open ProjectedCensusFV2BaseTime (dims scaleTime)
open ProjectedCensusFV2UnaryMath (power)
open ProjectedCensusFV2SelectedPairsTime (capacity selected)
open ProjectedCensusFV2C (bruteWitness SearchStep decodeWord eraseStep searchLoop)
open ProjectedCensusFV2Bounded (boundedWitnessStep)
open ProjectedCensusFV2FirstWitness (resultCode brute)
open ProjectedCensusFV2Inverse (inverses)
open ProjectedCensusFV8G (shorten)
open ProjectedCensusFV2CensusCall (move)
open ProjectedCensusFV2SeedTime (double)
variable {y : α → Word}
open ProjectedCensusFV2StepCases (step shrink Handles restrict overflow splitTime)
variable {hm : ∀ i, 1 < m i}
open ProjectedCensusFV2Fallback (reached trace_bound)
open ProjectedCensusFV2Bounded (erase_boundedWitnessStep bounded_terminal_witness_sound
  bounded_continuation_decoder_sound)
open ProjectedCensusFV2C (searchLoop_sound)
open ProjectedCensusFV8G (traceState)
open ProjectedCensusFV2CensusDispatch (empty)
variable {ps : α → List Pair} {res : α → Option Word}
open ProjectedCensusFV2IterationData (inputAt)
open ProjectedCensusFV2ProgramCap (cap bound)
open ProjectedCensusFV2WalkStep (advance forward back)
variable {v : α → Verifier}

open ProjectedCensusFV2TraceProgram (Start bounds)

def answer (M : Table q k) (a A m : ℕ) (hm : 1 < m) (v : Verifier) (t : ℕ) :=
  resultCode (searchLoop (step M a A _ hm) t
    (reached (oracle M a A) m hm v (v.n+1-t)))

theorem size (M : Table q k) (h : Start x m a A v) (hm : ∀ i, 1 < m i)
    (i : α) (t : ℕ) :
    (answer M a A _ (hm i) (v i) t).length ≤ (encodeNat (m i)).length := by
  cases t with
  | zero => simp [answer,searchLoop,resultCode]
  | succ t =>
    have hn := h.2.2.1 i
    have b := (bounds M h hm i ((v i).n+1-(t+1)) (by omega)).1
    unfold answer
    cases e : searchLoop _ _ _ with
    | none => simp [resultCode]
    | some w =>
      have l := ProjectedCensusFV2DecodeOption.len M a A _ (hm i) _ _ _ e
      simp only [resultCode,List.length_cons,encodeNat,List.length_append,List.length_replicate,
        List.length_nil,l]
      omega

theorem time (hM : Enumerates M a A) (ha : 1 ≤ a) (h : Start x m a A v)
    (hm : ∀ i, 1 < m i) :
    Poly x (fun i => resultCode (searchLoop (step M a A _ (hm i)) ((v i).n+1) (v i))) := by
  let n := fun i => (v i).n+1
  let f := fun i => answer M a A _ (hm i) (v i)
  have hn := (ProjectedCensusFV2ShortenTime.fields h.2.1).1
  have it : Poly x (fun i => f i (n i)) := by
    apply iterate n f _ (plus _ _ hn (constant _ (encodeNat 1))) (constant _ []) h.1.1
      (fun i t _ => size M h hm i t)
    let r := fun i : Index n => i.val.1
    let j := fun i : Index n => (v (r i)).n-i.val.2
    have a0 := ProjectedCensusFV2IterationData.fields x n f
    have st : Start (inputAt x n f) (m ∘ r) a A (v ∘ r) :=
      ⟨ProjectedCensusFV2EnumerationCall.move h.1 r (context (ident x)),context h.2.1,
        fun i => h.2.2.1 (r i),fun i => h.2.2.2 (r i)⟩
    have z := ProjectedCensusFV2TraceProgram.time hM ha st (fun i => hm (r i))
      (j := j) (diff (context hn) a0.1) (fun i => (Nat.sub_le _ _).trans (h.2.2.1 _))
    have e (i : Index n) : (v (r i)).n+1-i.val.2 = j i+1 := by
      have hi : i.val.2 < (v (r i)).n+1 := i.property
      unfold j
      omega
    have prev : Poly (inputAt x n f) (fun i => answer M a A _ (hm (r i)) (v (r i)) i.val.2) :=
      a0.2
    simp only [answer,e,ProjectedCensusFV2WalkStep.succ] at prev
    simp only [f,answer,Nat.add_sub_add_right]
    exact back (hm := fun i => hm (r i)) (j := fun i => i.val.2) hM ha z prev
  simpa only [f,n,answer,Nat.sub_self,reached,traceState] using it

end ProjectedCensusFV2ReverseTrace

#print axioms ProjectedCensusFV2ReverseTrace.answer
#print axioms ProjectedCensusFV2ReverseTrace.size
#print axioms ProjectedCensusFV2ReverseTrace.time
