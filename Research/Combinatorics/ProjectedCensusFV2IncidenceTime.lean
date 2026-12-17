module
public import Research.Combinatorics.ProjectedCensusFV2SmallCensus

@[expose] public section
namespace ProjectedCensusFV2IncidenceTime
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

def mask (K : ℕ) (S : Finset ℕ) := List.ofFn (fun j : Fin K => decide (j.val ∈ S))

theorem bit (h : Poly x (fun i => mask (K i) (S i))) (hj : NatTime x j)
    (lt : ∀ i, j i < K i) : BitTime x (fun i => decide (j i ∈ S i)) := by
  have e (i : α) : ((mask (K i) (S i))[j i]?).getD false = decide (j i ∈ S i) := by
    rw [List.getElem?_eq_getElem (by simpa [mask] using lt i)]
    simp [mask]
  simpa only [e] using ProjectedCensusFV2BitTab.read h hj

theorem count (f : α → ℕ → Bool) (hn : NatTime x n)
    (h : BitTime (params x n) (fun a => f a.val.1 a.val.2)) :
    NatTime x (fun i => ((Finset.range (n i)).filter (fun j => f i j = true)).card) := by
  let g := fun i j => if f i j then [true] else []
  have u := generate n g hn (conditional h (constant _ [true]) (constant _ []))
  have e (i : α) (k : ℕ) : ((List.range k).flatMap (g i)).length =
      ((Finset.range k).filter (fun j => f i j = true)).card := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ,List.flatMap_append,List.length_append,ih,Finset.range_add_one,
        Finset.filter_insert]
      cases t : f i k <;> simp [g,t]
  simpa only [row,e] using thenRun u (ProjectedCensusFV2UnaryMath.length _)

theorem cardinal (h : Poly x (fun i => mask (K i) (S i)))
    (hn : NatTime x n) (le : ∀ i, n i ≤ K i) :
    NatTime x (fun i => ((S i) ∩ Finset.range (n i)).card) := by
  have e (i : α) : (S i) ∩ Finset.range (n i) =
      (Finset.range (n i)).filter (fun j => decide (j ∈ S i) = true) := by
    ext
    simp [and_comm]
  simp only [e]
  apply count (fun i j => decide (j ∈ S i)) hn
  exact bit (K := fun a : Index n => K a.val.1) (S := fun a => S a.val.1)
    (lift h) (params_spec x n).1 (fun a => a.property.trans_le (le a.val.1))

end ProjectedCensusFV2IncidenceTime

#print axioms ProjectedCensusFV2IncidenceTime.mask
#print axioms ProjectedCensusFV2IncidenceTime.bit
#print axioms ProjectedCensusFV2IncidenceTime.count
#print axioms ProjectedCensusFV2IncidenceTime.cardinal
