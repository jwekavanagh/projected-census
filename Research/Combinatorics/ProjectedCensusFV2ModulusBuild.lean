module
public import Research.Combinatorics.ProjectedCensusFV2ArrayProduct

@[expose] public section
namespace ProjectedCensusFV2ModulusBuild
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

def frameA {m : ℕ} (n : ℕ) (p : (ℕ → F m) × (ℕ → F m)) :=
  entry (array n p.1) ++ array n p.2

theorem initTime (hm : NatTime x m) (hn : NatTime x n) :
    Poly x (fun i => frameA (n i) (ProjectedCensusFV2Array.build (F (m i)) 0)) := by
  have u (t : ℕ) : AT x n (fun i j => if j = t then (1 : F (m i)) else 0) := by
    apply build hn
    have c := ProjectedCensusFV2UnaryEq.equal _ (fun _ => t) (params_spec x n).1 (constant _ _)
    have h := selectF c (one (lift (n := n) hm)) (zero (lift (n := n) hm))
    simpa only [decide_eq_true_eq] using h
  exact pair (u 1) (u 0)

theorem nextTime (hm : NatTime x m) (hn : NatTime x n)
    (hj : NatTime x (fun i => 2^(j i+1)))
    (h : Poly x (fun i => frameA (n i) (ProjectedCensusFV2Array.build (F (m i)) (j i)))) :
    Poly x (fun i => frameA (n i) (ProjectedCensusFV2Array.build (F (m i)) (j i+1))) := by
  let p := fun i => ProjectedCensusFV2Array.build (F (m i)) (j i)
  let a := fun i => array (n i) (p i).1
  let b := fun i => array (n i) (p i).2
  have u : AT x n (fun i => (p i).1) := thenRun h (first a b)
  have v : AT x n (fun i => (p i).2) := thenRun h (second a b)
  exact pair (storeTime hm hn hj (addTime hn (productTime hm hn u u) (productTime hm hn v v)))
    (storeTime hm hn hj (productTime hm hn u v))

theorem storage (hm : NatTime x m) (hn : NatTime x n) :
    NatTime x (fun i => n i * (2*size (m i)+2)+1) := by
  have c (t : ℕ) : NatTime x (fun _ => t) := constant _ _
  exact plus _ _ (mul _ _ hn (plus _ _ (mul _ _ (c 2) (dims hm).1) (c 2))) (c 1)

theorem loopTime (hm : NatTime x m) (hn : NatTime x n)
    (hj : NatTime x j) (hp : NatTime x (fun i => 2^j i)) :
    Poly x (fun i => frameA (n i) (ProjectedCensusFV2Array.build (F (m i)) (j i))) := by
  let s := fun i t => frameA (n i) (ProjectedCensusFV2Array.build (F (m i)) t)
  have u := storage hm hn
  apply iterate j s _ hj (initTime hm hn) (pair u u)
  · intro i t _
    simp only [s,frameA,List.length_append,entry_length,ProjectedCensusFV2CoeffTime.length,
      encodeNat,List.length_replicate,List.length_singleton]
    omega
  · obtain ⟨a,b⟩ := fields x j s
    have c := plus _ (fun _ => 1) a (constant _ _)
    have e := ProjectedCensusFV2SeedTime.double c (context (s := s) (n := j) hp)
      (fun r => Nat.pow_le_pow_right (by decide) r.property)
    exact nextTime (m := fun a : Index j => m a.val.1) (n := fun a => n a.val.1)
      (j := fun a => a.val.2) (context hm) (context hn) e b

end ProjectedCensusFV2ModulusBuild

#print axioms ProjectedCensusFV2ModulusBuild.frameA
#print axioms ProjectedCensusFV2ModulusBuild.initTime
#print axioms ProjectedCensusFV2ModulusBuild.nextTime
#print axioms ProjectedCensusFV2ModulusBuild.storage
#print axioms ProjectedCensusFV2ModulusBuild.loopTime
