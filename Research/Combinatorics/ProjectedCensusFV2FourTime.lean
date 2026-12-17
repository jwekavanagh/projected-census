module
public import Research.Combinatorics.ProjectedCensusFV2ReduceTime
public import Research.Combinatorics.ProjectedCensusFV2ProjectionInputTime

@[expose] public section
namespace ProjectedCensusFV2FourTime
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

open Research.ProjectedCensus.BinaryLinear
open ProjectedCensusFV2Construct (four)
open ProjectedCensusFV2Inverse (width)
open ProjectedCensusFV2ProjectionInputTime (binaryInput coordinateTime)
open ProjectedCensusFV2ReduceTime (repeated evaluation)
variable {z : (i : α) → Vec (n i)}

theorem coord (hz : Poly x (fun i => List.ofFn (z i))) (hj : NatTime x j) :
    BitTime x (fun i => extend (z i) (j i)) := by
  have e (i : α) : (List.ofFn (z i))[j i]?.getD false = extend (z i) (j i) := by
    by_cases h : j i < n i
    · rw [List.getElem?_eq_getElem (by simpa using h)]
      simp [extend,h]
    · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_gt h)]
      simp [extend,h]
  simpa only [e] using ProjectedCensusFV2BitTab.read hz hj

theorem binary (hm : NatTime x m) (hs : NatTime x s) (hz : Poly x (fun i => List.ofFn (z i))) :
    AT x s (fun i => ProjectedCensusFV2Construct.input (F (m i)) (z i)) := by
  apply build hs
  exact binaryInput (m := fun a : Index s => m a.val.1) (n := fun a => n a.val.1)
    (v := fun a => z a.val.1) (j := fun a => a.val.2) (lift hm)
    (coord (n := fun a => n a.val.1) (z := fun a => z a.val.1) (lift hz) (params_spec x s).1)

theorem time (hm : NatTime x m) (hv : FT x v) (hz : Poly x (fun i => List.ofFn (z i)))
    {k : α → Fin 4} (hk : NatTime x (fun i => (k i).val)) :
    FT x (fun i => four (m i) (modulus (m i)) (v i) (z i) (k i)) := by
  have hs := scaleTime hm
  have hn := mul (fun _ => 2) _ (constant _ _) hs
  exact evaluation hm hs (n := fun i => 2*scale (m i)) (fun i => by omega)
    (repeated hm hn hs (fun _ => le_rfl) (ProjectedCensusFV2RelativeTime.time hm hn)
      (binary hm hn hz) (mul _ _ (logTime hm) hk)) hv

end ProjectedCensusFV2FourTime

#print axioms ProjectedCensusFV2FourTime.coord
#print axioms ProjectedCensusFV2FourTime.binary
#print axioms ProjectedCensusFV2FourTime.time
