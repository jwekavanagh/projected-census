module
public import Research.Combinatorics.ProjectedCensusFV2ReduceStep

@[expose] public section
namespace ProjectedCensusFV2ReduceTime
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
open ProjectedCensusFV2ArrayProduct (coeff storeTime productTime atRow addTime)
open ProjectedCensusFV2Array (coefficients relative)
open ProjectedCensusFV2ReciprocalTime (start)
open ProjectedCensusFV2RelativeTime (modulus subtract)
open ProjectedCensusFV2ModulusBuild (storage)
open ProjectedCensusFV2Modular (reduce square evaluate)
variable {s : α → ℕ}
open ProjectedCensusFV2ReduceStep (descend last step)

theorem division (hm : NatTime x m) (hn : NatTime x n) (hs : NatTime x s)
    (large : ∀ i, 2*s i ≤ n i) (he : AT x n g) (hf : AT x n f) :
    AT x n (fun i => reduce (s i) (g i) (s i) (f i)) := by
  simp only [← last]
  let st := fun i t => array (n i) (descend (s i) (g i) (f i) t)
  apply iterate s st _ hs hf (storage hm hn)
  · intro i t _
    simp only [st,ProjectedCensusFV2CoeffTime.length,encodeNat,List.length_append,
      List.length_replicate,List.length_singleton]
    omega
  · obtain ⟨a,b⟩ := fields x s st
    have d := diff (diff (context (s := st) (n := s) hs)
      (show NatTime _ (fun _ => 1) from constant _ _)) a
    exact step (m := fun a : Index s => m a.val.1) (n := fun a => n a.val.1)
      (s := fun a => s a.val.1) (g := fun a => g a.val.1)
      (f := fun a => descend (s a.val.1) (g a.val.1) (f a.val.1) a.val.2)
      (context hm) (context hn) (context hs) d
      (fun a => by have := large a.val.1; have := a.property; omega) (context he) b

theorem squaring (hm : NatTime x m) (hn : NatTime x n) (hs : NatTime x s)
    (large : ∀ i, 2*s i ≤ n i) (he : AT x n g) (hf : AT x n f) :
    AT x n (fun i => square (s i) (g i) (f i)) :=
  division hm hn hs large he (storeTime hm hn
    (diff (mul (fun _ => 2) _ (constant _ _) hs)
      (show NatTime x (fun _ => 1) from constant _ _)) (productTime hm hn hf hf))

theorem repeated (hm : NatTime x m) (hn : NatTime x n) (hs : NatTime x s)
    (large : ∀ i, 2*s i ≤ n i) (he : AT x n g) (hf : AT x n f) (hj : NatTime x j) :
    AT x n (fun i => ProjectedCensusFV2Modular.iterate (s i) (g i) (f i) (j i)) := by
  let st := fun i t => array (n i) (ProjectedCensusFV2Modular.iterate (s i) (g i) (f i) t)
  apply iterate j st _ hj hf (storage hm hn)
  · intro i t _
    simp only [st,ProjectedCensusFV2CoeffTime.length,encodeNat,List.length_append,
      List.length_replicate,List.length_singleton]
    omega
  · exact squaring (m := fun a : Index j => m a.val.1) (n := fun a => n a.val.1)
      (s := fun a => s a.val.1) (g := fun a => g a.val.1)
      (f := fun a => ProjectedCensusFV2Modular.iterate (s a.val.1) (g a.val.1) (f a.val.1) a.val.2)
      (context hm) (context hn) (context hs) (fun a => large a.val.1)
      (context he) (fields x j st).2

theorem evaluation (hm : NatTime x m) (hs : NatTime x s) (large : ∀ i, s i ≤ n i)
    (hf : AT x n f) (hv : FT x v) :
    FT x (fun i => evaluate (s i) (f i) (v i)) := by
  apply sum (fun i t => f i t * v i ^ t) hm hs
  have a := (params_spec x s).1
  exact times (m := fun a : Index s => m a.val.1) (lift hm)
    (access (n := fun a => n a.val.1) (f := fun a => f a.val.1)
      (lift hf) a (fun a => lt_of_lt_of_le a.property (large a.val.1)))
    (ProjectedCensusFV2BaseTime.pow (v := fun a => v a.val.1) (lift hm) (lift hv) a)

end ProjectedCensusFV2ReduceTime

#print axioms ProjectedCensusFV2ReduceTime.division
#print axioms ProjectedCensusFV2ReduceTime.squaring
#print axioms ProjectedCensusFV2ReduceTime.repeated
#print axioms ProjectedCensusFV2ReduceTime.evaluation
