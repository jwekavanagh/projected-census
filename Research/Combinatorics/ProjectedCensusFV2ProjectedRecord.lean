module
public import Research.Combinatorics.ProjectedCensusFV2IncidenceTime

@[expose] public section
namespace ProjectedCensusFV2ProjectedRecord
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

theorem matchTime (hw : Poly x w) (hp : NatTime x p) (hn : NatTime x n)
    (hj : NatTime x j) (lt : ∀ i, j i < 2^p i) :
    BitTime x (fun i => decide (valueAt (w i) (p i) (n i) = j i)) := by
  have u := slice hw (mul _ _ hn hp) hp
  have v := binary hj hp
  have t := thenRun (pair u v) (ProjectedCensusFV2WordTest.eq _ _)
  have e (i : α) : decide (bitsAt (readWire (w i)) (n i*p i) (p i) =
      ProjectedCensusFV8G.word (p i) (j i)) =
      decide (valueAt (w i) (p i) (n i) = j i) := by
    rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq,valueAt]
    constructor
    · intro h; rw [h,word_value _ _ (lt i)]
    · intro h
      rw [← h]
      simpa [bits_length] using (ProjectedCensusFV8G.word_inverse
        (bitsAt (readWire (w i)) (n i*p i) (p i))).symm
  simp only [e] at t
  exact t

theorem member (hw : Poly x w) (hp : NatTime x p) (hb : NatTime x b)
    (hj : NatTime x j) (lt : ∀ i, j i < 2^p i) :
    BitTime x (fun i => decide (j i ∈ projectedSet (w i) (b i) (p i))) := by
  let f := fun i t => !decide (valueAt (w i) (p i) t = j i)
  have t := ProjectedCensusFV2EveryTime.range b f hb
    (negate (matchTime (w := fun a : Index b => w a.val.1)
      (p := fun a => p a.val.1) (j := fun a => j a.val.1)
      (lift hw) (lift hp) (params_spec x b).1 (lift hj) (fun a => lt a.val.1)))
  have e (i : α) : (List.range (b i)).all (f i) =
      !decide (j i ∈ projectedSet (w i) (b i) (p i)) := by
    rw [Bool.eq_iff_iff]
    simp [List.all_eq_true,f,projected_mem]
  simpa only [e,Bool.not_not] using negate t

theorem time (hw : Poly x w) (hp : NatTime x p) (hb : NatTime x b)
    (pow : NatTime x (fun i => 2^p i)) :
    Poly x (fun i => mask (2^p i) (projectedSet (w i) (b i) (p i))) := by
  apply tab _ _ pow
  exact member (w := fun a : Index (fun i => 2^p i) => w a.val.1)
    (p := fun a => p a.val.1) (b := fun a => b a.val.1)
    (lift hw) (lift hp) (lift hb) (params_spec x _).1 (fun a => a.property)

end ProjectedCensusFV2ProjectedRecord

#print axioms ProjectedCensusFV2ProjectedRecord.matchTime
#print axioms ProjectedCensusFV2ProjectedRecord.member
#print axioms ProjectedCensusFV2ProjectedRecord.time
