module
public import Research.Combinatorics.ProjectedCensusFV2ReciprocalTime
public import Research.Combinatorics.ProjectedCensusFV2ProjectionInputTime

@[expose] public section
namespace ProjectedCensusFV2CoeffTime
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
open ProjectedCensusFV2Uniform (size base)
open ProjectedCensusFV2Inverse (scale scale_bounds)
open ProjectedCensusFV2Search (Bits select vectors)
open ProjectedCensusFV2FieldWire (FieldTime word)
open ProjectedCensusFV2FieldProduct (oneTime product powers)
open ProjectedCensusFV2ConvolutionTime (diff)
open ProjectedCensusFV2UnaryMath (mul power)
open ProjectedCensusFV2ModulusTime (selectTime)
variable {m n j : α → ℕ}
open ProjectedCensusFV2BaseTime (F FT reprF dims logTime scaleTime times)
open ProjectedCensusFV2EveryTime (inputs)
variable {v w : (i : α) → F (m i)}
open ProjectedCensusFV2BaseInverse (Point onPoint valTime up invTime elems listTime eqTime)
open ProjectedCensusFV2BaseTime (add sub zero one)
open ProjectedCensusFV2TupleQueries (listRange)
open ProjectedCensusFV2IterationData (iterate fields context)

def array {m : ℕ} (n : ℕ) (v : ℕ → F m) :=
  serialize ((List.range n).map (fun j => reprF (v j)))
abbrev AT (x : α → Word) {m : α → ℕ} (n : α → ℕ) (v : (i : α) → ℕ → F (m i)) :=
  Poly x (fun i => array (n i) (v i))
variable {f g : (i : α) → ℕ → F (m i)}

theorem build (hn : NatTime x n) (h : FT (params x n)
    (m := fun a : Index n => m a.val.1) (fun a => f a.val.1 a.val.2)) :
    AT x n f := listRange n (fun i j => reprF (f i j)) hn h

theorem access (hf : AT x n f) (hj : NatTime x j) (lt : ∀ i, j i < n i) :
    FT x (fun i => f i (j i)) := by
  have h := ProjectedCensusFV2EncodedLoop.access (fun i => List.range (n i))
    (fun i t => reprF (f i t)) j (fun i => by simpa using lt i) hf hj
  simpa only [List.getElem_range] using h

theorem length {b : ℕ} (k : ℕ) (a : ℕ → F b) :
    (array k a).length = k * (2*size b+2)+1 := by
  have h (l : List ℕ) :
      (data (l.map (fun j => reprF (a j)))).length = l.length * (2*size b+2) := by
    induction l with
    | nil => simp [data]
    | cons i l ih =>
      simp only [List.map_cons,data,List.flatMap_cons,List.length_append,emit,
        List.length_cons,entry_length,ProjectedCensusFV2ProjectionInputTime.repr_length,
        Nat.succ_mul l.length] at *
      omega
  simp [array,ProjectedCensusFV2ListScan.codec,h]

theorem sum (f : (i : α) → ℕ → F (m i)) (hm : NatTime x m) (hn : NatTime x n)
    (hf : FT (params x n) (m := fun a : Index n => m a.val.1)
      (fun a => f a.val.1 a.val.2)) :
    FT x (fun i => ∑ j ∈ Finset.range (n i), f i j) := by
  simp only [Finset.sum_range]
  exact ProjectedCensusFV2FieldSum.sum (b := fun i => size (m i))
    (n := n) (fun i j => f i j.val) (dims hm).1 hn hf

theorem leTime (hj : NatTime x j) (hn : NatTime x n) :
    BitTime x (fun i => decide (j i ≤ n i)) := by
  simpa only [Nat.sub_eq_zero_iff_le] using
    ProjectedCensusFV2UnaryEq.equal _ (fun _ => 0) (diff hj hn) (constant _ _)

theorem selectF {b : α → Bool} (hb : BitTime x b) (hv : FT x v) (hw : FT x w) :
    FT x (fun i => if b i then v i else w i) := by
  simp only [FT,apply_ite reprF]
  exact conditional hb hv hw

theorem stored {d : α → ℕ} (hm : NatTime x m) (hd : NatTime x d) (hj : NatTime x j)
    (hf : FT x (m := m) (fun i => f i (j i))) :
    FT x (fun i => ProjectedCensusFV2Array.store (d i) (f i) (j i)) := by
  have e (i : α) : ProjectedCensusFV2Array.store (d i) (f i) (j i) =
      if decide (j i ≤ d i) then f i (j i) else 0 := by
    by_cases h : j i ≤ d i <;> simp [ProjectedCensusFV2Array.store,h]
  simp only [e]
  exact selectF (leTime hj hd) hf (zero hm)

end ProjectedCensusFV2CoeffTime

#print axioms ProjectedCensusFV2CoeffTime.array
#print axioms ProjectedCensusFV2CoeffTime.build
#print axioms ProjectedCensusFV2CoeffTime.access
#print axioms ProjectedCensusFV2CoeffTime.length
#print axioms ProjectedCensusFV2CoeffTime.sum
#print axioms ProjectedCensusFV2CoeffTime.leTime
#print axioms ProjectedCensusFV2CoeffTime.selectF
#print axioms ProjectedCensusFV2CoeffTime.stored
