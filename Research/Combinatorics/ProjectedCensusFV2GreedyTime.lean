module
public import Research.Combinatorics.ProjectedCensusFV2RoundTime

@[expose] public section
namespace ProjectedCensusFV2GreedyTime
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

def state {K : ℕ} (L : List (Finset ℕ)) (y : Fin K) (t : ℕ) :=
  entry (flags (remaining (incidence K L) y Finset.univ t)) ++
    flags (chosen (incidence K L) y Finset.univ t)

theorem step (hK : NatTime x K) (h : Poly x (fun i => records (K i) (L i))) (hy : IT x y)
    (u : Poly x (fun i => state (L i) (y i) (j i))) :
    Poly x (fun i => state (L i) (y i) (j i+1)) := by
  let r := fun i => remaining (incidence (K i) (L i)) (y i) Finset.univ (j i)
  let s := fun i => chosen (incidence (K i) (L i)) (y i) Finset.univ (j i)
  let f := fun i => flags (r i)
  let g := fun i => flags (s i)
  have v : Flags x r := thenRun u (first f g)
  have t : Flags x s := thenRun u (second f g)
  have a := ProjectedCensusFV2BestTime.time hK h v hy
  have b := equal _ (fun _ => 0) (sizeTime (ProjectedCensusFV2HitTime.length h) v) (constant _ _)
  have z := conditional b t (ProjectedCensusFV2GreedyMask.add hK t a)
  simp only [decide_eq_true_eq,Finset.card_eq_zero] at z
  simp only [state,remaining,chosen,apply_ite flags]
  exact pair (ProjectedCensusFV2HitTime.remove h v a) z

theorem runTime (hK : NatTime x K) (h : Poly x (fun i => records (K i) (L i))) (hy : IT x y)
    (hj : NatTime x j) :
    Poly x (fun i => state (L i) (y i) (j i)) := by
  have r := ProjectedCensusFV2HitTime.length h
  let st := fun i t => state (L i) (y i) t
  apply iterate j st _ hj (pair (ProjectedCensusFV2GreedyMask.full r)
    (ProjectedCensusFV2GreedyMask.empty hK)) (pair r hK)
  · intro i t _
    simp only [st,state,List.length_append,entry_length,flags,List.length_ofFn,encodeNat,
      List.length_replicate,List.length_singleton]
    omega
  · exact step (x := ProjectedCensusFV2IterationData.inputAt x j st)
      (K := fun p : Index j => K p.val.1) (L := fun p : Index j => L p.val.1)
      (y := fun p => y p.val.1) (j := fun p => p.val.2) (context (n := j) (s := st) hK) (context (n := j) (s := st) h)
      (context (n := j) (s := st) hy) (fields x j st).2

theorem time (hK : NatTime x K) (h : Poly x (fun i => records (K i) (L i))) (hy : IT x y)
    (hd : NatTime x d) (pos : ∀ i, 0 < d i) :
    Flags x (fun i => chosen (incidence (K i) (L i)) (y i) Finset.univ
      (roundBudget (K i) (d i) (L i).length)) := by
  let j := fun i => roundBudget (K i) (d i) (L i).length
  have u := runTime hK h hy (ProjectedCensusFV2RoundTime.time hK hd pos
    (ProjectedCensusFV2HitTime.length h))
  exact thenRun u (second
    (fun i => flags (remaining (incidence (K i) (L i)) (y i) Finset.univ (j i)))
    (fun i => flags (chosen (incidence (K i) (L i)) (y i) Finset.univ (j i))))

end ProjectedCensusFV2GreedyTime

#print axioms ProjectedCensusFV2GreedyTime.state
#print axioms ProjectedCensusFV2GreedyTime.step
#print axioms ProjectedCensusFV2GreedyTime.runTime
#print axioms ProjectedCensusFV2GreedyTime.time
