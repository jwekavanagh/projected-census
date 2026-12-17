module
public import Research.Combinatorics.ProjectedCensusFV2GreedyMask

@[expose] public section
namespace ProjectedCensusFV2HitTime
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

theorem length (h : Poly x (fun i => records (K i) (L i))) :
    NatTime x (fun i => (L i).length) := by
  simpa only [List.length_map] using ProjectedCensusFV2ListScan.length _ h

theorem entryTime (h : Poly x (fun i => records (K i) (L i)))
    {t : (i : α) → Fin (L i).length} (ht : IT x t) (hy : IT x y) :
    BitTime x (fun i => incidence (K i) (L i) (t i) (y i)) := by
  have a := ProjectedCensusFV2EncodedLoop.access (β := fun _ => Finset ℕ)
    L (fun i => mask (K i)) (fun i => (t i).val) (fun i => (t i).isLt) h ht
  exact ProjectedCensusFV2IncidenceTime.bit a hy (fun i => (y i).isLt)

def marked {K : ℕ} (L : List (Finset ℕ)) (V : Finset (Fin L.length)) (y : Fin K) (b : Bool) :=
  V.filter (fun t => incidence K L t y = b)

theorem select (h : Poly x (fun i => records (K i) (L i))) (hv : Flags x V)
    (hy : IT x y) (b : Bool) :
    Flags x (fun i => marked (L i) (V i) (y i) b) := by
  let R := fun i => (L i).length
  let t := fun q : Index R => (⟨q.val.2,q.property⟩ : Fin (L q.val.1).length)
  have ht : IT (params x R) t := (params_spec x R).1
  have u := get (U := fun q : Index R => V q.val.1) (lift hv) ht
  have v := entryTime (L := fun q : Index R => L q.val.1) (K := fun q : Index R => K q.val.1)
    (t := t) (y := fun q => y q.val.1) (lift h) ht (lift hy)
  have e (q : Index R) :
      (decide (t q ∈ V q.val.1) && (incidence (K q.val.1) (L q.val.1) (t q) (y q.val.1) == b)) =
      decide (t q ∈ marked (L q.val.1) (V q.val.1) (y q.val.1) b) := by
    rw [Bool.eq_iff_iff]; simp [marked]
  have a := logic (fun r s => r && (s == b)) _ _ u v
  simp only [e] at a
  exact tab _ _ (length h) a

theorem score (h : Poly x (fun i => records (K i) (L i))) (hv : Flags x V) (hy : IT x y) :
    NatTime x (fun i => hitCount (incidence (K i) (L i)) (V i) (y i)) :=
  sizeTime (length h) (select h hv hy true)

theorem remove (h : Poly x (fun i => records (K i) (L i))) (hv : Flags x V) (hy : IT x y) :
    Flags x (fun i => removeHits (incidence (K i) (L i)) (V i) (y i)) := by
  have e (i : α) : removeHits (incidence (K i) (L i)) (V i) (y i) =
      marked (L i) (V i) (y i) false := by
    ext; simp [removeHits,marked]
  simp only [e]
  exact select h hv hy false

end ProjectedCensusFV2HitTime

#print axioms ProjectedCensusFV2HitTime.length
#print axioms ProjectedCensusFV2HitTime.entryTime
#print axioms ProjectedCensusFV2HitTime.marked
#print axioms ProjectedCensusFV2HitTime.select
#print axioms ProjectedCensusFV2HitTime.score
#print axioms ProjectedCensusFV2HitTime.remove
