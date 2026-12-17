module
public import Research.Combinatorics.ProjectedCensusFV2RelativeTime

@[expose] public section
namespace ProjectedCensusFV2ReduceStep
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

def adjust {m : ℕ} (s j : ℕ) (e f : ℕ → F m) :=
  store (s+j-1) (fun i => f i - f (s+j) * (if j ≤ i then e (i-j) else 0))

def descend {m : ℕ} (s : ℕ) (e f : ℕ → F m) : ℕ → ℕ → F m
  | 0 => f
  | t+1 => adjust s (s-1-t) e (descend s e f t)

theorem last {m : ℕ} (s : ℕ) (e f : ℕ → F m) :
    descend s e f s = reduce s e s f := by
  have inv (t : ℕ) (ht : t ≤ s) :
      reduce s e (s-t) (descend s e f t) = reduce s e s f := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have p := ih (by omega)
      rw [show s-t = s-1-t+1 by omega,reduce] at p
      rw [show s-(t+1) = s-1-t by omega,descend]
      exact p
  simpa only [Nat.sub_self,reduce] using inv s le_rfl

theorem offset (hm : NatTime x m) (hn : NatTime x n) (hj : NatTime x j)
    (hf : AT x n f) :
    AT x n (fun i t => if j i ≤ t then f i (t-j i) else 0) := by
  have t := (params_spec x n).1
  have u := access (m := fun a : Index n => m a.val.1) (n := fun a => n a.val.1)
    (f := fun a => f a.val.1) (lift hf) (diff t (lift hj))
    (fun a => lt_of_le_of_lt (Nat.sub_le _ _) a.property)
  apply build hn
  simpa only [decide_eq_true_eq] using selectF (m := fun a : Index n => m a.val.1) (leTime (lift hj) t) u (zero (m := fun a : Index n => m a.val.1) (lift hm))

theorem step (hm : NatTime x m) (hn : NatTime x n) (hs : NatTime x s)
    (hj : NatTime x j) (lt : ∀ i, s i + j i < n i) (he : AT x n g) (hf : AT x n f) :
    AT x n (fun i => adjust (s i) (j i) (g i) (f i)) := by
  have u := plus _ _ hs hj
  exact storeTime hm hn (diff u (show NatTime x (fun _ => 1) from constant _ _))
    (subtract hm hn (access hf u lt) hf (offset hm hn hj he))

end ProjectedCensusFV2ReduceStep

#print axioms ProjectedCensusFV2ReduceStep.adjust
#print axioms ProjectedCensusFV2ReduceStep.descend
#print axioms ProjectedCensusFV2ReduceStep.last
#print axioms ProjectedCensusFV2ReduceStep.offset
#print axioms ProjectedCensusFV2ReduceStep.step
