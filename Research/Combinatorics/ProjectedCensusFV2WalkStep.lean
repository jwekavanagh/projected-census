module
public import Research.Combinatorics.ProjectedCensusFV2DecodeOption

@[expose] public section
namespace ProjectedCensusFV2WalkStep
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

def advance (s : Verifier) (u : SearchStep) :=
  match eraseStep u with
  | .inl _ => s
  | .inr t => t

theorem succ (M : Table q k) (a A m : ℕ) (hm : 1 < m) (v : Verifier) (j : ℕ) :
    let s := reached (oracle M a A) m hm v j
    reached (oracle M a A) m hm v (j+1) = advance s (step M a A m hm s) := by
  dsimp only [advance,ProjectedCensusFV2StepCases.step]
  rw [erase_boundedWitnessStep (oracle M a A) _ _ _ (dataFor m hm) (inverses (tables m) (width m))]
  exact traceState.eq_2 _ _ _

theorem forward (hM : Enumerates M a A) (ha : 1 ≤ a) (h : Stage x m a A s) :
    Poly x (fun i => program (advance (s i) (step M a A _ (hm i) (s i)))) := by
  apply ProjectedCensusFV2CensusDispatch.time (hm := hm) hM ha h
  constructor
  · intro β r v eq _
    simp only [Function.comp_def,eq,advance,eraseStep]
    exact reindex h.2.1 r
  · intro β r ps lt eq hp
    simp only [Function.comp_def,eq,advance,shrink,eraseStep]
    exact ProjectedCensusFV2ShortenTime.time (s := s ∘ r) (reindex h.1.1 r)
      (reindex h.2.1 r) lt hp

theorem back (hM : Enumerates M a A) (ha : 1 ≤ a) (h : Stage x m a A s)
    (prev : Poly x (fun i => resultCode (searchLoop (step M a A _ (hm i)) (j i)
      (advance (s i) (step M a A _ (hm i) (s i)))))) :
    Poly x (fun i => resultCode (searchLoop (step M a A _ (hm i)) (j i+1) (s i))) := by
  apply ProjectedCensusFV2CensusDispatch.time (hm := hm) hM ha h
  constructor
  · intro β r v eq hv
    simp only [Function.comp_def,searchLoop,eq]
    exact hv
  · intro β r ps lt eq hp
    have tv := reindex prev r
    simp only [eq,advance,shrink,eraseStep] at tv
    simp only [Function.comp_def,searchLoop,eq,shrink]
    apply ProjectedCensusFV2DecodeOption.time (s := s ∘ r) (ps := ps)
      (reindex h.1.1 r) (reindex (ProjectedCensusFV2ShortenTime.fields h.2.1).1 r) lt hp tv
    intro i w hw
    exact ProjectedCensusFV2DecodeOption.len M a A _ (hm (r i)) _ _ w hw

end ProjectedCensusFV2WalkStep

#print axioms ProjectedCensusFV2WalkStep.advance
#print axioms ProjectedCensusFV2WalkStep.succ
#print axioms ProjectedCensusFV2WalkStep.forward
#print axioms ProjectedCensusFV2WalkStep.back
