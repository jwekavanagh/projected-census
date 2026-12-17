module
public import Research.Combinatorics.ProjectedCensusFV2CubeTime
public import Research.Combinatorics.ProjectedCensusFV2EveryTime
public import Research.Combinatorics.ProjectedCensusFV2ConvolutionTime

@[expose] public section
namespace ProjectedCensusFV2ModulusTime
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
open ProjectedCensusFV2Exact (digit bit bit_sum)
open ProjectedCensusFV2Search (Bits)
variable {b : α → ℕ} {v w z : (i : α) → Bits (b i)}
open ProjectedCensusFV2FieldWire


open ProjectedCensusFV2Search (vectors matchesProduct test select)
open ProjectedCensusFV2EveryTime (inputs)
open ProjectedCensusFV2CubeTime (cube build)

abbrev Points (b : α → ℕ) := Σ i, Bits (b i)

def extend (x : α → Word) (b : α → ℕ) : Points b → Word :=
  inputs x (fun _ => word)

theorem outer {y : α → Word} (b : α → ℕ) (h : Poly x y) :
    Poly (extend x b) (fun a => y a.1) :=
  thenRun (first (fun a : Points b => x a.1) (fun a => word a.2)) (reindex h Sigma.fst)

theorem inner (x : α → Word) (b : α → ℕ) :
    FieldTime (b := fun a : Points b => b a.1) (extend x b) (fun a => a.2) :=
  second (fun a : Points b => x a.1) (fun a => word a.2)

theorem matchTime (hz : FieldTime x z) (hv : FieldTime x v) (hw : FieldTime x w) :
    BitTime x (fun i => matchesProduct (z i) (v i) (w i)) := by
  have h := plus _ _ (ProjectedCensusFV2UnaryMath.mul _ _
    (show NatTime x (fun _ => 2) from constant _ _) (width hz))
    (show NatTime x (fun _ => 1) from constant _ _)
  unfold matchesProduct
  apply ProjectedCensusFV2EveryTime.range _ _ h
  exact ProjectedCensusFV2ConvolutionTime.matchBit (x := params x (fun i => 2*b i+1))
    (z := fun a => z a.val.1) (v := fun a => v a.val.1) (w := fun a => w a.val.1)
    (b := fun a => b a.val.1) (lift hz) (lift hv) (lift hw) (params_spec _ _).1

theorem checkFactor (hz : FieldTime x z) (hv : FieldTime x v)
    (hc : Poly x (fun i => serialize (cube (b i)))) :
    BitTime x (fun i => (vectors (b i)).all fun u => !(matchesProduct (z i) (v i) u)) := by
  apply ProjectedCensusFV2EveryTime.all (fun i => vectors (b i)) (fun _ => word) _ hc
  have h := matchTime (b := fun a : Points b => b a.1)
    (z := fun a => z a.1) (v := fun a => v a.1) (w := fun a => a.2)
    (outer b hz) (outer b hv) (inner x b)
  exact logic (fun a _ => !a) _ _ h h

theorem testTime (hz : FieldTime x z) (hc : Poly x (fun i => serialize (cube (b i)))) :
    BitTime x (fun i => test (z i)) := by
  unfold test
  apply ProjectedCensusFV2EveryTime.all (fun i => vectors (b i)) (fun _ => word) _ hc
  exact checkFactor (b := fun a : Points b => b a.1)
    (z := fun a => z a.1) (v := fun a => a.2) (outer b hz) (inner x b) (outer b hc)

theorem selectTime (hb : NatTime x b) (hc : NatTime x (fun i => 2^b i)) :
    FieldTime (b := b) x (fun i => select (b i)) := by
  have table := build hb hc
  exact ProjectedCensusFV2EveryTime.choose (fun i => vectors (b i)) (fun _ => word)
    (fun _ => test) (fun _ => 0) table
    (testTime (b := fun a : Points b => b a.1) (z := fun a => a.2)
      (inner x b) (outer b table)) (ProjectedCensusFV2FieldWire.zero hb)

end ProjectedCensusFV2ModulusTime

#print axioms ProjectedCensusFV2ModulusTime.extend
#print axioms ProjectedCensusFV2ModulusTime.outer
#print axioms ProjectedCensusFV2ModulusTime.inner
#print axioms ProjectedCensusFV2ModulusTime.matchTime
#print axioms ProjectedCensusFV2ModulusTime.checkFactor
#print axioms ProjectedCensusFV2ModulusTime.testTime
#print axioms ProjectedCensusFV2ModulusTime.selectTime
