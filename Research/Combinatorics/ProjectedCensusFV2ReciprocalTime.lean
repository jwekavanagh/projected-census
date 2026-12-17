module
public import Research.Combinatorics.ProjectedCensusFV2BaseInverse

@[expose] public section
namespace ProjectedCensusFV2ReciprocalTime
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

open ProjectedCensusFV2Parameter (artin outsideTest firstGood)
open ProjectedCensusFV2Reciprocal (initial)

theorem artinTime (hm : NatTime x m) (hv : FT x v) :
    FT x (fun i => artin (v i)) :=
  add (ProjectedCensusFV2BaseTime.pow hm hv (show NatTime x (fun _ => 2) from constant _ _)) hv

theorem outside (hm : NatTime x m) (hv : FT x v) :
    BitTime x (fun i => outsideTest (v i) (elems (m i))) := by
  have e (i : α) (l : List (F (m i))) : outsideTest (v i) l =
      l.all (fun a => !decide (artin a = v i)) := by
    induction l with
    | nil => rfl
    | cons a l ih => simp [outsideTest,ih,decide_not]
  simp only [e]
  apply ProjectedCensusFV2EveryTime.all (fun i => elems (m i)) (fun _ => reprF) _ (listTime hm)
  have t := eqTime (m := fun p : Point m => m p.1) (w := fun p => v p.1)
    (artinTime (up m hm) (valTime x m)) (up m hv)
  exact logic (fun a _ => !a) _ _ t t

theorem start (hm : NatTime x m) :
    FT x (fun i => initial (elems (m i))) := by
  have e (i : α) (f : F (m i) → Bool) (l : List (F (m i))) :
      firstGood f l = l.find? f := by
    induction l with
    | nil => rfl
    | cons a l ih => cases h : f a <;> simp [firstGood,List.find?,ih,h]
  simp only [initial,e]
  apply ProjectedCensusFV2EveryTime.choose (fun i => elems (m i)) (fun _ => reprF)
    (fun i a => outsideTest a (elems (m i)) && outsideTest a⁻¹ (elems (m i)))
    (fun _ => 0) (listTime hm) _ (zero hm)
  exact logic (fun a b => a && b) _ _ (outside (up m hm) (valTime x m))
    (outside (up m hm) (invTime (up m hm) (valTime x m)))

end ProjectedCensusFV2ReciprocalTime

#print axioms ProjectedCensusFV2ReciprocalTime.artinTime
#print axioms ProjectedCensusFV2ReciprocalTime.outside
#print axioms ProjectedCensusFV2ReciprocalTime.start
