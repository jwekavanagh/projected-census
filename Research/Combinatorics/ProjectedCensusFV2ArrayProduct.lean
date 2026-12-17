module
public import Research.Combinatorics.ProjectedCensusFV2CoeffTime

@[expose] public section
namespace ProjectedCensusFV2ArrayProduct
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
open ProjectedCensusFV2CoeffTime (AT array build access sum leTime selectF stored)
open ProjectedCensusFV2Array (store)
variable {f g : (i : α) → ℕ → F (m i)}

theorem coeff (hm : NatTime x m) (hf : AT x n f) (hg : AT x n g)
    (hj : NatTime x j) (lt : ∀ i, j i < n i) :
    FT x (fun i => ProjectedCensusFV2Array.product (f i) (g i) (j i)) := by
  let l := fun i => j i + 1
  have hl : NatTime x l := plus _ (fun _ => 1) hj (constant _ _)
  let u := fun a : Index l => a.val.2
  let M := fun a : Index l => m a.val.1
  let N := fun a : Index l => n a.val.1
  have e (a : Index l) : u a ≤ j a.val.1 := Nat.le_of_lt_succ a.property
  have t := (params_spec x l).1
  have a := access (m := M) (n := N) (f := fun a => f a.val.1) (lift hf) t
    (fun a => (e a).trans_lt (lt _))
  have b := access (m := M) (n := N) (f := fun a => g a.val.1) (lift hg)
    (diff (lift hj) t) (fun a => lt_of_le_of_lt (Nat.sub_le _ _) (lt _))
  simp only [ProjectedCensusFV2Array.product,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact sum (fun i r => f i r * g i (j i-r)) hm hl (times (lift hm) a b)

theorem storeTime {d : α → ℕ} (hm : NatTime x m) (hn : NatTime x n)
    (hd : NatTime x d) (hf : AT x n f) :
    AT x n (fun i => store (d i) (f i)) := by
  apply build hn
  have t := (params_spec x n).1
  exact stored (m := fun a : Index n => m a.val.1) (f := fun a => f a.val.1)
    (lift hm) (lift hd) t
    (access (n := fun a : Index n => n a.val.1) (m := fun a => m a.val.1)
      (f := fun a => f a.val.1) (lift hf) t (fun a => a.property))

theorem productTime (hm : NatTime x m) (hn : NatTime x n) (hf : AT x n f) (hg : AT x n g) :
    AT x n (fun i => ProjectedCensusFV2Array.product (f i) (g i)) := by
  apply build hn
  exact coeff (m := fun a : Index n => m a.val.1) (n := fun a => n a.val.1)
    (f := fun a => f a.val.1) (g := fun a => g a.val.1)
    (lift hm) (lift hf) (lift hg) (params_spec x n).1 (fun a => a.property)

theorem atRow (hf : AT x n f) : FT (params x n) (m := fun a : Index n => m a.val.1)
    (fun a => f a.val.1 a.val.2) :=
  access (m := fun a : Index n => m a.val.1) (n := fun a => n a.val.1)
    (f := fun a => f a.val.1) (lift hf) (params_spec x n).1 (fun a => a.property)

theorem addTime (hn : NatTime x n) (hf : AT x n f) (hg : AT x n g) :
    AT x n (fun i j => f i j + g i j) :=
  build hn (add (atRow hf) (atRow hg))

end ProjectedCensusFV2ArrayProduct

#print axioms ProjectedCensusFV2ArrayProduct.coeff
#print axioms ProjectedCensusFV2ArrayProduct.storeTime
#print axioms ProjectedCensusFV2ArrayProduct.productTime
#print axioms ProjectedCensusFV2ArrayProduct.atRow
#print axioms ProjectedCensusFV2ArrayProduct.addTime
