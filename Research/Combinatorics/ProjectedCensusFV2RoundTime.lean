module
public import Research.Combinatorics.ProjectedCensusFV2BestTime

@[expose] public section
namespace ProjectedCensusFV2RoundTime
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

theorem quotient (hK : NatTime x K) (hd : NatTime x d) (pos : ∀ i, 0 < d i) :
    NatTime x (fun i => K i / d i) := by
  have e (i : α) : K i / d i =
      ((Finset.range (K i)).filter (fun j => decide ((j+1)*d i ≤ K i) = true)).card := by
    have u : (Finset.range (K i)).filter (fun j => decide ((j+1)*d i ≤ K i) = true) =
        Finset.range (K i / d i) := by
      ext j
      simp only [Finset.mem_filter,Finset.mem_range,decide_eq_true_eq,
        ← Nat.le_div_iff_mul_le (pos i)]
      have := Nat.div_le_self (K i) (d i)
      omega
    rw [u,Finset.card_range]
  simp only [e]
  apply ProjectedCensusFV2IncidenceTime.count _ hK
  have j := plus _ (fun _ => 1) (params_spec x K).1 (constant _ _)
  exact leTime (mul _ _ j (lift hd)) (lift hK)

theorem log (hn : NatTime x n) : NatTime x (fun i => Nat.log 2 (n i)) := by
  have u := thenRun hn (ProjectedCensusFV2WidthScan.measure n)
  have e (k : ℕ) : Nat.log 2 k = ProjectedCensusFV2WidthScan.count k - 1 := by
    by_cases h : k = 0
    · simp [h,ProjectedCensusFV2WidthScan.count]
    · simp [ProjectedCensusFV2WidthScan.count,h,Nat.log2_eq_log_two]
  simp only [e]
  exact diff u (show NatTime x (fun _ => 1) from constant _ _)

theorem time (hK : NatTime x K) (hd : NatTime x d) (pos : ∀ i, 0 < d i) (hr : NatTime x R) :
    NatTime x (fun i => roundBudget (K i) (d i) (R i)) := by
  have u : NatTime x (fun _ => 1) := constant _ _
  exact mul _ _ (plus _ _ (quotient hK hd pos) u) (plus _ _ (log hr) u)

end ProjectedCensusFV2RoundTime

#print axioms ProjectedCensusFV2RoundTime.quotient
#print axioms ProjectedCensusFV2RoundTime.log
#print axioms ProjectedCensusFV2RoundTime.time
