module
public import Research.Combinatorics.ProjectedCensusFV2WalkStep

@[expose] public section
namespace ProjectedCensusFV2ProgramCap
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

open ProjectedCensusFV8G (qCap kCap layerCost)
open ProjectedCensusFV2GatePop (tape)

def cap (m : ℕ) := 2*(m+gCap m)+3+gCap m*(2*(m+gCap m)+8)

theorem bound (s : Verifier) (m : ℕ) (hn : s.n ≤ m) (hg : s.gs.length ≤ gCap m) :
    (program s).length ≤ (encodeNat (cap m)).length := by
  have ht := (ProjectedCensusFV2VerifiedEval.tape_length s.gs s.n (m+gCap m) s.hw
    (Nat.add_le_add hn hg)).trans (Nat.mul_le_mul_right _ hg)
  have := s.ho
  simp [program,tape,encodeNat,cap] at ht ⊢
  omega

theorem time (h : NatTime x m) : NatTime x (fun i => cap (m i)) := by
  have c (j : ℕ) : NatTime x (fun _ => j) := constant _ _
  have q := mul _ _ (c 64) (power _ (plus _ _ h (c 2)) 2)
  have u := mul _ _ q (power _ q 4)
  have v := plus _ _ (mul _ _ (c 6) h) (c 6)
  have d := plus _ _ (mul _ _ (plus _ _ h (c 1))
    (plus _ _ (c 1) (mul _ _ u v))) (c 1)
  have g : NatTime x (fun i => gCap (m i)) := plus _ _ h (mul _ _ h d)
  have t := mul _ _ (c 2) (plus _ _ h g)
  exact plus _ _ (plus _ _ t (c 3)) (mul _ _ g (plus _ _ t (c 8)))

end ProjectedCensusFV2ProgramCap

#print axioms ProjectedCensusFV2ProgramCap.cap
#print axioms ProjectedCensusFV2ProgramCap.bound
#print axioms ProjectedCensusFV2ProgramCap.time
