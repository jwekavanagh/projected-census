module
public import Research.Combinatorics.ProjectedCensusFV2HitTime

@[expose] public section
namespace ProjectedCensusFV2BestTime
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
open ProjectedCensusFV2HitTime (score)

def best {K : ℕ} (L : List (Finset ℕ)) (V : Finset (Fin L.length)) (d : Fin K) (j : ℕ) :=
  bestLabel (hitCount (incidence K L) V) d ((List.finRange K).drop (K-j))

theorem step {K : ℕ} (L : List (Finset ℕ)) (V : Finset (Fin L.length)) (d : Fin K)
    (j : ℕ) (lt : j < K) :
    let u := best L V d j
    let t : Fin K := ⟨K-1-j,by omega⟩
    let f := hitCount (incidence K L) V
    best L V d (j+1) = if f u ≤ f t then t else u := by
  have p : K-(j+1) < (List.finRange K).length := by rw [List.length_finRange]; omega
  unfold best
  rw [List.drop_eq_getElem_cons p,List.getElem_finRange,bestLabel,
    show K-(j+1)+1 = K-j by omega]
  simp only [show K-(j+1) = K-1-j by omega]
  rfl

theorem next (hK : NatTime x K) (h : Poly x (fun i => records (K i) (L i))) (hv : Flags x V)
    (hj : NatTime x j) (lt : ∀ i, j i < K i)
    (u : IT x (fun i => best (L i) (V i) (y i) (j i))) :
    IT x (fun i => best (L i) (V i) (y i) (j i+1)) := by
  let t := fun i => (⟨K i-1-j i,by have := lt i; omega⟩ : Fin (K i))
  have v : IT x t := diff (diff hK (show NatTime x (fun _ => 1) from constant _ _)) hj
  have z := conditional (leTime (score h hv u) (score h hv v)) v u
  have e (i : α) := step (L i) (V i) (y i) (j i) (lt i)
  simp only [IT,NatTime,e,apply_ite Fin.val,apply_ite encodeNat]
  simpa only [decide_eq_true_eq,t] using z

theorem time (hK : NatTime x K) (h : Poly x (fun i => records (K i) (L i))) (hv : Flags x V)
    (hy : IT x y) :
    IT x (fun i => selectLabel (incidence (K i) (L i)) (y i) (V i)) := by
  let st := fun i j => encodeNat (best (L i) (V i) (y i) j).val
  have e (i : α) : selectLabel (incidence (K i) (L i)) (y i) (V i) =
      best (L i) (V i) (y i) (K i) := by simp [best,selectLabel]; rfl
  simp only [e]
  have init : Poly x (fun i => st i 0) := by
    have d (i : α) : (List.finRange (K i)).drop (K i) = [] := List.drop_eq_nil_of_le (by simp)
    simp only [st,best,Nat.sub_zero,d,bestLabel]
    exact hy
  apply iterate K st _ hK init hK
  · intro i t _
    have := (best (L i) (V i) (y i) t).isLt
    simp only [st,encodeNat,List.length_append,List.length_replicate,List.length_singleton]
    omega
  · obtain ⟨a,b⟩ := fields x K st
    exact next (K := fun q : Index K => K q.val.1) (L := fun q : Index K => L q.val.1)
      (V := fun q => V q.val.1) (y := fun q => y q.val.1)
      (context hK) (context h) (context hv) a (fun q => q.property) b

end ProjectedCensusFV2BestTime

#print axioms ProjectedCensusFV2BestTime.best
#print axioms ProjectedCensusFV2BestTime.step
#print axioms ProjectedCensusFV2BestTime.next
#print axioms ProjectedCensusFV2BestTime.time
