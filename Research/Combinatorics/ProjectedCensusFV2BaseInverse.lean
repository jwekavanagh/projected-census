module
public import Research.Combinatorics.ProjectedCensusFV2BaseTime

@[expose] public section
namespace ProjectedCensusFV2BaseInverse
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

def elems (m : ℕ) : List (F m) := vectors (size m)

theorem listTime (hm : NatTime x m) :
    Poly x (fun i => serialize ((elems (m i)).map reprF)) :=
  ProjectedCensusFV2CubeTime.build (dims hm).1 (dims hm).2

theorem eqTime (hv : FT x v) (hw : FT x w) :
    BitTime x (fun i => decide (v i = w i)) := by
  have inj (i : α) : (reprF (v i) = reprF (w i)) ↔ v i = w i :=
    (ProjectedCensusFV2PruneTime.injective (m := size (m i))).eq_iff
  simpa only [inj] using thenRun (pair hv hw) (ProjectedCensusFV2WordTest.eq _ _)

abbrev Point (m : α → ℕ) := Σ i, F (m i)
def onPoint (x : α → Word) (m : α → ℕ) := inputs x (β := fun i => F (m i)) (fun _ => reprF)

theorem valTime (x : α → Word) (m : α → ℕ) :
    FT (onPoint x m) (m := fun p : Point m => m p.1) (fun p => p.2) :=
  second (fun p : Point m => x p.1) (fun p => reprF p.2)

theorem up (m : α → ℕ) {y : α → Word} (h : Poly x y) :
    Poly (onPoint x m) (fun p => y p.1) :=
  thenRun (first (fun p : Point m => x p.1) (fun p => reprF p.2)) (reindex h Sigma.fst)

theorem invTime (hm : NatTime x m) (hv : FT x v) :
    FT x (fun i => (v i)⁻¹) := by
  have e (i : α) : (v i)⁻¹ = ((elems (m i)).find? (fun u => decide (v i*u = 1))).getD 0 := by
    change ProjectedCensusFV2Shift.inverse (select (size (m i))) (v i) = _
    rfl
  simp only [e]
  apply ProjectedCensusFV2EveryTime.choose (fun i => elems (m i)) (fun _ => reprF)
    (fun i u => decide (v i*u = 1)) (fun _ => 0) (listTime hm) _ (ProjectedCensusFV2BaseTime.zero hm)
  exact eqTime (times (v := fun p : Point m => v p.1) (w := fun p => p.2)
    (up m hm) (up m hv) (valTime x m)) (ProjectedCensusFV2BaseTime.one (up m hm))

end ProjectedCensusFV2BaseInverse

#print axioms ProjectedCensusFV2BaseInverse.elems
#print axioms ProjectedCensusFV2BaseInverse.listTime
#print axioms ProjectedCensusFV2BaseInverse.eqTime
#print axioms ProjectedCensusFV2BaseInverse.onPoint
#print axioms ProjectedCensusFV2BaseInverse.valTime
#print axioms ProjectedCensusFV2BaseInverse.up
#print axioms ProjectedCensusFV2BaseInverse.invTime
