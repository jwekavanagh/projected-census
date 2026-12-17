module
public import Research.Combinatorics.ProjectedCensusFV2RecordCensus

@[expose] public section
namespace ProjectedCensusFV2GreedyMask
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

def flags {r : ℕ} (S : Finset (Fin r)) := List.ofFn (fun j => decide (j ∈ S))
abbrev Flags (x : α → Word) {R : α → ℕ} (U : (i : α) → Finset (Fin (R i))) :=
  Poly x (fun i => flags (U i))

theorem get (hu : Flags x U) (hz : IT x z) :
    BitTime x (fun i => decide (z i ∈ U i)) := by
  have e (i : α) : ((flags (U i))[(z i).val]?).getD false = decide (z i ∈ U i) := by
    rw [List.getElem?_eq_getElem (by simp [flags])]
    simp [flags]
  simpa only [e] using ProjectedCensusFV2BitTab.read hu hz

theorem size_eq {r : ℕ} (u : Finset (Fin r)) :
    u.card = ((Finset.range r).filter (fun j => ((flags u)[j]?).getD false = true)).card := by
  let f : Fin r ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
  have e : u.map f = (Finset.range r).filter (fun j => ((flags u)[j]?).getD false = true) := by
    ext j
    by_cases h : j < r
    · simp only [Finset.mem_map,Finset.mem_filter,Finset.mem_range,
        List.getElem?_eq_getElem (show j < (flags u).length by simpa [flags] using h)]
      simp [flags,h,f]
      constructor
      · rintro ⟨a,ha,rfl⟩; exact ha
      · exact fun ha => ⟨⟨j,h⟩,ha,rfl⟩
    · simp only [Finset.mem_map,Finset.mem_filter,Finset.mem_range,h,false_and,iff_false]
      rintro ⟨i,_,rfl⟩
      exact h i.isLt
  rw [← e,Finset.card_map]

theorem sizeTime (hr : NatTime x R) (hu : Flags x U) :
    NatTime x (fun i => (U i).card) := by
  simp only [size_eq]
  exact ProjectedCensusFV2IncidenceTime.count (fun i j => ((flags (U i))[j]?).getD false)
    hr (ProjectedCensusFV2BitTab.read (lift hu) (params_spec x R).1)

theorem empty (hr : NatTime x R) : Flags x (fun i => (∅ : Finset (Fin (R i)))) := by
  apply tab _ _ hr
  simp only [Finset.notMem_empty,decide_false]
  exact constant _ _

theorem full (hr : NatTime x R) : Flags x (fun i => (Finset.univ : Finset (Fin (R i)))) := by
  apply tab _ _ hr
  simp only [Finset.mem_univ,decide_true]
  exact constant _ _

theorem add (hr : NatTime x R) (hu : Flags x U) (hz : IT x z) :
    Flags x (fun i => insert (z i) (U i)) := by
  apply tab _ _ hr
  let a := fun p : Index R => (⟨p.val.2,p.property⟩ : Fin (R p.val.1))
  have t : IT (params x R) a := (params_spec x R).1
  have u := ProjectedCensusFV2MatrixOps.same t (b := fun p : Index R => z p.val.1) (lift hz)
  have v := get (U := fun p : Index R => U p.val.1) (lift hu) t
  have e (p : Index R) : decide (a p ∈ insert (z p.val.1) (U p.val.1)) =
      (decide (a p = z p.val.1) || decide (a p ∈ U p.val.1)) := by
    rw [Bool.eq_iff_iff]; simp
  have t' := logic (· || ·) _ _ u v
  simp only [← e] at t'
  exact t'

end ProjectedCensusFV2GreedyMask

#print axioms ProjectedCensusFV2GreedyMask.flags
#print axioms ProjectedCensusFV2GreedyMask.get
#print axioms ProjectedCensusFV2GreedyMask.size_eq
#print axioms ProjectedCensusFV2GreedyMask.sizeTime
#print axioms ProjectedCensusFV2GreedyMask.empty
#print axioms ProjectedCensusFV2GreedyMask.full
#print axioms ProjectedCensusFV2GreedyMask.add
