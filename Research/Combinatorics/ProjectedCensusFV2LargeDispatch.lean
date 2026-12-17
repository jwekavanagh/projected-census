module
public import Research.Combinatorics.ProjectedCensusFV2StepCases

@[expose] public section
namespace ProjectedCensusFV2LargeDispatch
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

def scanResult (M : Table q k) (a A m : ℕ) (s : Verifier) :=
  smallScan (oracle M a A) s.n s.o (scale m ^ 4) s.gs

theorem large (hM : Enumerates M a A) (ha : 1 ≤ a) (h : Stage x m a A s)
    (lt : ∀ i, width (m i) < (s i).n)
    (miss : ∀ i, scanResult M a A (m i) (s i) = none)
    (u : Handles x s m (fun i => step M a A _ (hm i) (s i)) y) : Poly x y := by
  let ps := fun i => selected M a A (m i) (s i)
  let cap := fun i => 2^(width (m i)-1)
  have eq (i : α) : step M a A _ (hm i) (s i) =
      if (ps i).length = 0 then .inl none else if (ps i).length ≤ cap i then
        shrink (m i) (s i) (ps i) (lt i) else .inl (bruteWitness (s i)) := by
    unfold ProjectedCensusFV2StepCases.step boundedWitnessStep
    unfold scanResult at miss
    rw [dite_eq_left (lt i),miss i]
    rfl
  have hp := ProjectedCensusFV2SelectedPairsTime.time hM h hm (fun i => (lt i).le)
  have len : NatTime x (fun i => (ps i).length) := by
    simpa only [List.length_map] using ProjectedCensusFV2ListScan.length
      (fun i => (ps i).map (tag (width (m i)))) hp
  have hc : NatTime x cap := double (diff (widthTime h.1.1) (n := fun _ => 1)
    (constant _ _)) (capacity h.1.1) (fun _ => Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
  let Z := fun i => (ps i).length = 0
  apply splitTime (P := Z) (equal _ (fun _ => 0) len (constant _ _))
  · apply u.1 Subtype.val (fun _ => none)
    · intro i
      exact (eq i.val).trans (ite_eq_left i.property)
    · exact constant _ []
  · let r := (Subtype.val : {i // ¬ Z i} → α)
    let P := fun i => (ps (r i)).length ≤ cap (r i)
    apply splitTime (P := P) (reindex (leTime len hc) r)
    · let z := r ∘ (Subtype.val : Subtype P → _)
      apply u.2 z (ps ∘ z) (fun i => lt (z i))
      · intro i
        exact (eq _).trans ((ite_eq_right i.val.property).trans (ite_eq_left i.property))
      · exact reindex hp z
    · let z := r ∘ (Subtype.val : {i // ¬ P i} → _)
      apply u.1 z (fun i => bruteWitness (s (z i)))
      · intro i
        exact (eq _).trans ((ite_eq_right i.val.property).trans (ite_eq_right i.property))
      · exact overflow (M := M) ha (move h z (ident _)) (fun i => hm (z i))
          (fun i => lt (z i)) (fun i => i.property)

end ProjectedCensusFV2LargeDispatch

#print axioms ProjectedCensusFV2LargeDispatch.scanResult
#print axioms ProjectedCensusFV2LargeDispatch.large
