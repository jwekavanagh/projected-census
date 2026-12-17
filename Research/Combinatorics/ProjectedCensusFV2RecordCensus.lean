module
public import Research.Combinatorics.ProjectedCensusFV2RetainTime

@[expose] public section
namespace ProjectedCensusFV2RecordCensus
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

def records (K : ℕ) (r : List (Finset ℕ)) := serialize (r.map (mask K))

theorem scanTime (hM : Enumerates M a A) (h : Stage x m a A s) (hb : NatTime x b)
    (le : ∀ i, b i ≤ bCap (m i)) (hr : Poly x (fun i => rows (rs i)))
    (pow : NatTime x (fun i => 2^(rs i).length)) (fit : ∀ i, Fits (s i) (m i) (rs i)) :
    Poly x (fun i => records (2^(rs i).length)
      (recordsFor (oracle M a A) (s i).n (s i).o (b i) (s i).gs (rs i))) := by
  let K := fun i => 2^(rs i).length
  let f := fun i j => extractRecords (b i) (rs i).length (j+1)
    (oracle M a A (largeQuery (s i).n (s i).o (b i) (j+1) (s i).gs (rs i))
      (b i * (rs i).length))
  have j := plus _ (fun _ => 1) (params_spec x K).1 (constant _ _)
  have t := ProjectedCensusFV2CensusCall.large hM
    (ProjectedCensusFV2CensusCall.move h (fun q : Index K => q.val.1) (params_spec x K).2)
    (lift hb) (fun q => le q.val.1) j (rs := fun q : Index K => rs q.val.1) (fun q => q.property)
    (lift hr) (lift pow) (fun q => fit q.val.1)
  have u := ProjectedCensusFV2RetainTime.all t
    (lift (ProjectedCensusFV2ProjectionGuard.count hr)) (lift hb) j (lift pow) (fun q => q.property)
  have v := generate K (fun i j => data ((f i j).map (mask (K i)))) pow (strip _ u)
  apply pack
  simpa only [row,data,recordsFor,List.map_flatMap,List.flatMap_assoc,K,f] using v

end ProjectedCensusFV2RecordCensus

#print axioms ProjectedCensusFV2RecordCensus.records
#print axioms ProjectedCensusFV2RecordCensus.scanTime
