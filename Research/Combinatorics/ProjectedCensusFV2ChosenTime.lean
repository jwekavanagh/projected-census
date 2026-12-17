module
public import Research.Combinatorics.ProjectedCensusFV2GreedyTime

@[expose] public section
namespace ProjectedCensusFV2ChosenTime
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

theorem repr {K : ℕ} (S : Finset (Fin K)) :
    mask K (S.map ⟨Fin.val,Fin.val_injective⟩) = flags S := by
  unfold mask flags
  congr 1
  funext i
  rw [Bool.eq_iff_iff]
  simp

theorem select (hK : NatTime x K) (pos : ∀ i, 0 < K i)
    (h : Poly x (fun i => records (K i) (L i))) (hd : NatTime x d) (good : ∀ i, 0 < d i) :
    Poly x (fun i => mask (K i) (selectRecords (K i) (d i) (L i))) := by
  simp only [selectRecords,pos,dite_true,repr]
  exact ProjectedCensusFV2GreedyTime.time hK h
    (y := fun i => ⟨0,pos i⟩) (constant _ (encodeNat 0)) hd good

def tagged (r : List Row) (S : Finset ℕ) :=
  ((List.range (2^r.length)).filter (fun y => decide (y ∈ S))).map (fun y => (r,y))

theorem emitTime (hr : Poly x (fun i => rows (rs i))) (hp : NatTime x p)
    (pow : NatTime x (fun i => 2^(rs i).length))
    (h : Poly x (fun i => mask (2^(rs i).length) (S i))) :
    Poly x (fun i => pairs (p i) (tagged (rs i) (S i))) := by
  let K := fun i => 2^(rs i).length
  let f := fun i j => if j ∈ S i then emit (tag (p i) (rs i,j)) else []
  have e (i : α) (l : List ℕ) :
      data (((l.filter (fun y => decide (y ∈ S i))).map (fun y => (rs i,y))).map (tag (p i))) =
        l.flatMap (f i) := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      unfold data at *
      by_cases ha : a ∈ S i <;> simp [ha,f] <;> simpa [f] using ih
  have j := (params_spec x K).1
  have t := ProjectedCensusFV2IncidenceTime.bit (K := fun a : Index K => K a.val.1)
    (S := fun a => S a.val.1) (lift h) j (fun a => a.property)
  unfold pairs
  apply pack
  simp only [tagged,e]
  apply generate K f pow
  have v := pair (lift (n := K) hr) (binary j (lift hp))
  have y := conditional t (concat (constant _ [true]) (thenRun v (escape _))) (constant _ [])
  simp only [decide_eq_true_eq] at y
  exact y

theorem one (hM : Enumerates M a A) (h : Stage x m a A s) (hb : NatTime x b)
    (pos : ∀ i, 0 < b i) (le : ∀ i, b i ≤ bCap (m i)) (hr : Poly x (fun i => rows (rs i)))
    (pow : NatTime x (fun i => 2^(rs i).length)) (fit : ∀ i, Fits (s i) (m i) (rs i))
    (hp : NatTime x p) :
    Poly x (fun i => pairs (p i) (pairsFor (oracle M a A) (s i).n (s i).o (b i) (s i).gs (rs i))) :=
  emitTime hr hp pow (select pow (fun _ => by positivity)
    (ProjectedCensusFV2RecordCensus.scanTime hM h hb le hr pow fit) hb pos)

end ProjectedCensusFV2ChosenTime

#print axioms ProjectedCensusFV2ChosenTime.repr
#print axioms ProjectedCensusFV2ChosenTime.select
#print axioms ProjectedCensusFV2ChosenTime.tagged
#print axioms ProjectedCensusFV2ChosenTime.emitTime
#print axioms ProjectedCensusFV2ChosenTime.one
