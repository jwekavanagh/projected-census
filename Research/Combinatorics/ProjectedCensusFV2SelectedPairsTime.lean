module
public import Research.Combinatorics.ProjectedCensusFV2ChosenTime

@[expose] public section
namespace ProjectedCensusFV2SelectedPairsTime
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

theorem capacity (hm : NatTime x m) : NatTime x (fun i => 2^width (m i)) := by
  simp only [width,pow_mul]
  exact power _ (dims hm).2 4

def selected (M : Table q k) (a A m : ℕ) (v : Verifier) :=
  selectedPairs (oracle M a A) v.n v.o (scale m ^ 3) v.gs (family (tables m) (width m) v.n)

theorem time (hM : Enumerates M a A) (h : Stage x m a A s) (hm : ∀ i, 1 < m i)
    (le : ∀ i, width (m i) ≤ (s i).n) :
    Poly x (fun i => pairs (width (m i)) (selected M a A (m i) (s i))) := by
  let l := fun i => family (tables (m i)) (width (m i)) (s i).n
  let β := fun i => {r // r ∈ l i}
  let enc := fun (i : α) (r : β i) => rows r.val
  let f := fun i r => (pairsFor (oracle M a A) (s i).n (s i).o (scale (m i)^3)
    (s i).gs r).map (tag (width (m i)))
  have hl : Poly x (fun i => serialize ((l i).attach.map (enc i))) := by
    have eq (i : α) : (l i).attach.map (enc i) = (l i).map rows := List.attach_map_val
    simp only [eq]
    exact ProjectedCensusFV2LookupTime.projections h.1.1
      (ProjectedCensusFV2ShortenTime.fields h.2.1).1 le
  have u : Poly (inputs x enc) (fun q => x q.1) :=
    first (fun q : Σ i, β i => x q.1) (fun q => enc q.1 q.2)
  have v : Poly (inputs x enc) (fun q => rows q.2.val) :=
    second (fun q : Σ i, β i => x q.1) (fun q => enc q.1 q.2)
  have g := ProjectedCensusFV2CensusCall.move h Sigma.fst u
  have e (q : Σ i, β i) : q.2.val.length = width (m q.1) :=
    (dataFor _ (hm q.1)).width _ (h.2.2.1 q.1) _ q.2.property
  have t := ProjectedCensusFV2ChosenTime.one hM g (power _ (scaleTime g.1.1) 3)
    (fun q => Nat.pow_pos (lt_of_lt_of_le (by have := hm q.1; omega : 0 < m q.1)
      (ProjectedCensusFV2Inverse.scale_bounds _ (hm q.1)).1))
    (fun q => (census_bounds _ (hm q.1)).1.trans (census_bounds _ (hm q.1)).2)
    (rs := fun q => q.2.val) v (by simp only [e]; exact capacity g.1.1)
    (fun q => ⟨(e q).le.trans ((le q.1).trans (h.2.2.1 q.1)),
      (dataFor _ (hm q.1)).bounded _ (h.2.2.1 q.1) _ q.2.property,
      ProjectedCensusFV2Fallback.row_size _ (hm q.1) _ _ q.2.property⟩)
    (widthTime g.1.1)
  have eq (i : α) : (l i).attach.flatMap (fun r => f i r.val) = (l i).flatMap (f i) := by
    simp only [List.flatMap_def]
    exact congrArg List.flatten (show (l i).attach.map (fun r => f i r.val) = (l i).map (f i)
      from List.attach_map_val)
  simp only [pairs,selected,selectedPairs,List.map_flatMap]
  change Poly x (fun i => serialize ((l i).flatMap (f i)))
  simp only [← eq]
  exact
    ProjectedCensusFV2EncodedLoop.expand (β := β) (fun i => (l i).attach) enc
      (fun i r => f i r.val) hl t

end ProjectedCensusFV2SelectedPairsTime

#print axioms ProjectedCensusFV2SelectedPairsTime.capacity
#print axioms ProjectedCensusFV2SelectedPairsTime.selected
#print axioms ProjectedCensusFV2SelectedPairsTime.time
