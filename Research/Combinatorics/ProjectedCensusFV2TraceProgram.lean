module
public import Research.Combinatorics.ProjectedCensusFV2ProgramCap

@[expose] public section
namespace ProjectedCensusFV2TraceProgram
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

def Start (x : α → Word) (m : α → ℕ) (a A : ℕ) (v : α → Verifier) :=
  Ready x m a A ∧ Poly x (fun i => program (v i)) ∧
  (∀ i, (v i).n ≤ m i) ∧ ∀ i, (v i).gs.length ≤ m i

theorem bounds (M : Table q k) (h : Start x m a A v) (hm : ∀ i, 1 < m i)
    (i : α) (t : ℕ) (le : t ≤ m i) :
    let z := reached (oracle M a A) _ (hm i) (v i) t
    z.n ≤ m i ∧ z.gs.length ≤ gCap (m i) := by
  have b := trace_bound (oracle M a A) _ (hm i) (v i) (h.2.2.1 i) (h.2.2.2 i) t le
  exact ⟨b.1,b.2.1⟩

theorem time (hM : Enumerates M a A) (ha : 1 ≤ a) (h : Start x m a A v)
    (hm : ∀ i, 1 < m i) (hj : NatTime x j) (le : ∀ i, j i ≤ m i) :
    Stage x m a A (fun i => reached (oracle M a A) _ (hm i) (v i) (j i)) := by
  refine ⟨h.1,?_,fun i => (bounds M h hm i _ (le i)).1,fun i => (bounds M h hm i _ (le i)).2⟩
  let z := fun i t => reached (oracle M a A) _ (hm i) (v i) t
  let f := fun i t => program (z i t)
  apply iterate j f (fun i => encodeNat (cap (m i))) hj h.2.1
    (ProjectedCensusFV2ProgramCap.time h.1.1)
  · intro i t ht
    have b := bounds M h hm i t (ht.trans (le i))
    exact bound _ _ b.1 b.2
  · let r := fun i : Index j => i.val.1
    have b (i : Index j) := bounds M h hm (r i) i.val.2 (i.property.le.trans (le _))
    have st : Stage (inputAt x j f) (m ∘ r) a A (fun i => z (r i) i.val.2) :=
      ⟨ProjectedCensusFV2EnumerationCall.move h.1 r (context (ident x)),
        (ProjectedCensusFV2IterationData.fields x j f).2,fun i => (b i).1,fun i => (b i).2⟩
    simp only [f,z,ProjectedCensusFV2WalkStep.succ]
    exact forward (hm := fun i => hm (r i)) hM ha st

end ProjectedCensusFV2TraceProgram

#print axioms ProjectedCensusFV2TraceProgram.Start
#print axioms ProjectedCensusFV2TraceProgram.bounds
#print axioms ProjectedCensusFV2TraceProgram.time
