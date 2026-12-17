module
public import Research.Combinatorics.ProjectedCensusFV2LargeDispatch

@[expose] public section
namespace ProjectedCensusFV2CensusDispatch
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

open ProjectedCensusFV2LargeDispatch (scanResult large)

theorem empty {v : α → Option Word} (h : Poly x (fun i => resultCode (v i))) :
    BitTime x (fun i => decide (v i = none)) := by
  have e (i : α) : (v i = none) = ((resultCode (v i)).length = 0) := by
    cases v i <;> simp [resultCode]
  simp only [e]
  exact equal _ (fun _ => 0) (thenRun h (ProjectedCensusFV2UnaryMath.length _)) (constant _ _)

theorem wide (hM : Enumerates M a A) (ha : 1 ≤ a) (h : Stage x m a A s)
    (lt : ∀ i, width (m i) < (s i).n)
    (u : Handles x s m (fun i => step M a A _ (hm i) (s i)) y) : Poly x y := by
  let v := fun i => scanResult M a A (m i) (s i)
  have hv := ProjectedCensusFV2SmallCensus.scanTime hM h (power _ (scaleTime h.1.1) 4)
    (fun i => (census_bounds _ (hm i)).2)
  apply splitTime (empty (v := v) hv)
  · let r := (Subtype.val : {i // v i = none} → α)
    exact large (hm := fun i => hm (r i)) hM ha (move h r (ident _))
      (fun i => lt (r i)) (fun i => i.property) (restrict u r)
  · apply u.1 Subtype.val (v ∘ Subtype.val)
    · intro i
      obtain ⟨w,hw⟩ := Option.ne_none_iff_exists'.mp i.property
      change v i.val = some w at hw
      unfold ProjectedCensusFV2StepCases.step boundedWitnessStep
      simp only [Function.comp_apply]
      unfold v scanResult at *
      rw [dite_eq_left (lt _),hw]
    · exact reindex hv Subtype.val

theorem time (hM : Enumerates M a A) (ha : 1 ≤ a) (h : Stage x m a A s)
    (u : Handles x s m (fun i => step M a A _ (hm i) (s i)) y) : Poly x y := by
  have hn := (ProjectedCensusFV2ShortenTime.fields h.2.1).1
  apply splitTime (leTime hn (widthTime h.1.1))
  · apply u.1 Subtype.val (fun i => bruteWitness (s i.val))
    · intro i
      unfold ProjectedCensusFV2StepCases.step boundedWitnessStep
      simp only [dite_eq_right (not_lt.mpr i.property)]
    · let r := (Subtype.val : {i // (s i).n ≤ width (m i)} → α)
      exact brute (s := fun i => s (r i)) (reindex h.2.1 r)
        (double (reindex hn r) (reindex (capacity h.1.1) r)
          (fun i => Nat.pow_le_pow_right (by decide) i.property))
  · let r := (Subtype.val : {i // ¬ (s i).n ≤ width (m i)} → α)
    exact wide (hm := fun i => hm (r i)) hM ha (move h r (ident _))
      (fun i => lt_of_not_ge i.property) (restrict u r)

end ProjectedCensusFV2CensusDispatch

#print axioms ProjectedCensusFV2CensusDispatch.empty
#print axioms ProjectedCensusFV2CensusDispatch.wide
#print axioms ProjectedCensusFV2CensusDispatch.time
