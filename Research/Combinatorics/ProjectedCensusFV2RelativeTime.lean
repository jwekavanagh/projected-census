module
public import Research.Combinatorics.ProjectedCensusFV2ModulusBuild

@[expose] public section
namespace ProjectedCensusFV2RelativeTime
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

open ProjectedCensusFV2ModulusBuild (loopTime)
open ProjectedCensusFV2ProjectionInputTime (fromBit)
open ProjectedCensusFV2Reciprocal (initial)

theorem subtract (hm : NatTime x m) (hn : NatTime x n) (hv : FT x v)
    (hf : AT x n f) (hg : AT x n g) :
    AT x n (fun i t => f i t - v i * g i t) :=
  build hn (sub (atRow hf) (times (m := fun a : Index n => m a.val.1)
    (v := fun a => v a.val.1) (lift hm) (lift hv) (atRow hg)))

theorem compute (hm : NatTime x m) (hn : NatTime x n)
    (hj : NatTime x j) (hp : NatTime x (fun i => 2^j i)) :
    AT x n (fun i => relative (elems (m i)) (j i)) := by
  let p := fun i => ProjectedCensusFV2Array.build (F (m i)) (j i)
  let a := fun i => array (n i) (p i).1
  let b := fun i => array (n i) (p i).2
  have h := loopTime hm hn hj hp
  have u : AT x n (fun i => (p i).1) := thenRun h (first a b)
  have v : AT x n (fun i => (p i).2) := thenRun h (second a b)
  exact storeTime hm hn hp (subtract hm hn (start hm) u v)

def modulus (m : ℕ) := relative (elems m) (Nat.clog 2 m)

theorem time (hm : NatTime x m) (hn : NatTime x n) :
    AT x n (fun i => modulus (m i)) :=
  compute hm hn (logTime hm) (scaleTime hm)

theorem spec (m : ℕ) :
    ∃ E : Polynomial (F m), ProjectedCensusFV2Array.Represents (modulus m) E ∧
      E.Monic ∧ Irreducible E ∧ E.natDegree = scale m := by
  let _ : Fintype (F m) := (base m).finite
  exact ProjectedCensusFV2Array.relative_spec (F := F m) (base m).two
    (elems m) (fun x => ProjectedCensusFV2Search.vectors_full x) (Nat.clog 2 m)

end ProjectedCensusFV2RelativeTime

#print axioms ProjectedCensusFV2RelativeTime.subtract
#print axioms ProjectedCensusFV2RelativeTime.compute
#print axioms ProjectedCensusFV2RelativeTime.modulus
#print axioms ProjectedCensusFV2RelativeTime.time
#print axioms ProjectedCensusFV2RelativeTime.spec
