module
public import Research.Combinatorics.ProjectedCensusFV2SelectedPairsTime

@[expose] public section
namespace ProjectedCensusFV2StepCases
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

def step (M : Table q k) (a A m : ℕ) (hm : 1 < m) : Verifier → SearchStep :=
  boundedWitnessStep (oracle M a A) _ _ _ (dataFor m hm) (inverses (tables m) (width m))

def shrink (m : ℕ) (v : Verifier) (ps : List Pair) (lt : width m < v.n) : SearchStep :=
  .inr (shorten (width m) (inverses (tables m) (width m)) v ps lt,
    decodeWord (width m) (inverses (tables m) (width m)) v ps)

def Handles (x : α → Word) (s : α → Verifier) (m : α → ℕ) (u : α → SearchStep)
    (y : α → Word) :=
  (∀ {β : Type} (r : β → α) (v : β → Option Word),
    (∀ i, u (r i) = .inl (v i)) → Poly (x ∘ r) (resultCode ∘ v) → Poly (x ∘ r) (y ∘ r)) ∧
  (∀ {β : Type} (r : β → α) (ps : β → List Pair) (lt : ∀ i, width (m (r i)) < (s (r i)).n),
    (∀ i, u (r i) = shrink (m (r i)) (s (r i)) (ps i) (lt i)) →
    Poly (x ∘ r) (fun i => pairs (width (m (r i))) (ps i)) → Poly (x ∘ r) (y ∘ r))

theorem restrict {u : α → SearchStep} (h : Handles x s m u y) {β : Type} (r : β → α) :
    Handles (x ∘ r) (s ∘ r) (m ∘ r) (u ∘ r) (y ∘ r) :=
  ⟨fun z => h.1 (r ∘ z),fun z => h.2 (r ∘ z)⟩

theorem overflow (ha : 1 ≤ a) (h : Stage x m a A s) (hm : ∀ i, 1 < m i)
    (lt : ∀ i, width (m i) < (s i).n)
    (big : ∀ i, ¬ (selected M a A (m i) (s i)).length ≤ 2^(width (m i)-1)) :
    Poly x (fun i => resultCode (bruteWitness (s i))) := by
  obtain ⟨N,hN⟩ := ProjectedCensusFV2Fallback.fits _ _ _ ha
    (ProjectedCensusFV2WireAPI.reply_bound _ _ _ (writes M a A))
  apply brute h.2.1
  apply double (ProjectedCensusFV2ShortenTime.fields h.2.1).1
    (u := fun _ => 2^N) (constant _ _)
  intro i
  apply Nat.pow_le_pow_right (by decide)
  apply (h.2.2.1 i).trans
  by_contra! hbig
  exact big i (hN _ hbig.le (hm i) _ (h.2.2.1 i) (h.2.2.2 i) (lt i))

theorem splitTime {P : α → Prop} [DecidablePred P] (hp : BitTime x (fun i => decide (P i)))
    (pos : Poly (x ∘ (Subtype.val : Subtype P → α)) (y ∘ Subtype.val))
    (neg : Poly (x ∘ (Subtype.val : {i // ¬ P i} → α)) (y ∘ Subtype.val)) :
    Poly x y :=
  branch _ hp y (reindex pos (fun i : {a // decide (P a) = true} => ⟨i.val,of_decide_eq_true i.property⟩))
    (reindex neg (fun i : {a // decide (P a) = false} => ⟨i.val,of_decide_eq_false i.property⟩))

end ProjectedCensusFV2StepCases

#print axioms ProjectedCensusFV2StepCases.step
#print axioms ProjectedCensusFV2StepCases.shrink
#print axioms ProjectedCensusFV2StepCases.Handles
#print axioms ProjectedCensusFV2StepCases.restrict
#print axioms ProjectedCensusFV2StepCases.overflow
#print axioms ProjectedCensusFV2StepCases.splitTime
