module
public import Research.Combinatorics.ProjectedCensusFV2FirstWitness

@[expose] public section
namespace ProjectedCensusFV2SmallCensus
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
open ProjectedCensusFV2FirstWitness (resultCode)

theorem slice (hw : Poly x w) (hj : NatTime x j) (hn : NatTime x n) :
    Poly x (fun i => bitsAt (readWire (w i)) (j i) (n i)) := by
  have eq (z : Word) (a n : ℕ) : bitsAt (readWire z) a n =
      (List.range n).map (fun j => readWire z (a+j)) := by
    induction n generalizing a with
    | zero => rfl
    | succ n ih =>
      rw [bitsAt,ih,List.range_succ_eq_map,List.map_cons,List.map_map,Nat.add_zero]
      congr 1
      apply List.map_congr_left
      intro j _
      simp only [Function.comp_apply,show a+j.succ = a+1+j by omega]
  simp only [eq]
  have h := generate n (fun i t => [readWire (w i) (j i + t)]) hn
    (ProjectedCensusFV2BitTab.read (lift hw) (plus _ _ (lift hj) (params_spec x n).1))
  have e (i : α) (l : List ℕ) : l.flatMap (fun t => [readWire (w i) (j i + t)]) =
      l.map (fun t => readWire (w i) (j i + t)) := by
    induction l <;> simp_all only [List.flatMap_nil,List.flatMap_cons,List.map_nil,
      List.map_cons,List.singleton_append]
  simpa only [row,e] using h

theorem words (hw : Poly x w) (hb : NatTime x b) (hn : NatTime x n) :
    Poly x (fun i => serialize (replyWords (b i) (n i) (w i))) := by
  have z := ProjectedCensusFV2UnaryEq.equal _ _ (thenRun hw (ProjectedCensusFV2UnaryMath.length _))
    (mul _ _ hb hn)
  have v := listRange b (fun i t => bitsAt (readWire (w i)) (t*n i) (n i)) hb
    (slice (lift hw) (mul _ _ (params_spec x b).1 (lift hn)) (lift hn))
  simp only [replyWords,apply_ite serialize]
  simpa only [decide_eq_true_eq] using conditional z v (constant _ (serialize []))

theorem block (hM : Enumerates M a A) (h : Stage x m a A s) (hb : NatTime x b)
    (le : ∀ i, b i ≤ bCap (m i)) :
    Poly x (fun i => serialize ((oracle M a A (smallQuery (s i).n (s i).o (b i) (s i).gs)
      (b i * (s i).n)).flatMap (replyWords (b i) (s i).n))) := by
  have u := ProjectedCensusFV2CensusCall.small hM h hb le
  let y := fun p : Σ _ : α, Word => x p.1
  let v := fun p : Σ _ : α, Word => p.2
  apply ProjectedCensusFV2EncodedLoop.expand (β := fun _ => Word) _ (fun _ => id)
    (fun i => replyWords (b i) (s i).n)
  · simpa using u
  · exact words (second y v) (thenRun (first y v) (reindex hb Sigma.fst))
      (thenRun (first y v) (reindex (fields h.2.1).1 Sigma.fst))

theorem scanTime (hM : Enumerates M a A) (h : Stage x m a A s) (hb : NatTime x b)
    (le : ∀ i, b i ≤ bCap (m i)) :
    Poly x (fun i => resultCode (smallScan (oracle M a A) (s i).n (s i).o (b i) (s i).gs)) := by
  apply ProjectedCensusFV2FirstWitness.time h.2.1
  unfold smallCandidates
  apply pack
  have j := plus _ (fun _ => 1) (params_spec x b).1 (constant _ _)
  have u := block hM (ProjectedCensusFV2CensusCall.move h (fun q : Index b => q.val.1)
    (params_spec x b).2) j (fun q => q.property.trans_le (le q.val.1))
  have t := generate b (fun i r => data ((oracle M a A
    (smallQuery (s i).n (s i).o (r+1) (s i).gs) ((r+1)*(s i).n)).flatMap
      (replyWords (r+1) (s i).n))) hb (strip _ u)
  simpa only [row,data,List.flatMap_assoc] using t

end ProjectedCensusFV2SmallCensus

#print axioms ProjectedCensusFV2SmallCensus.slice
#print axioms ProjectedCensusFV2SmallCensus.words
#print axioms ProjectedCensusFV2SmallCensus.block
#print axioms ProjectedCensusFV2SmallCensus.scanTime
