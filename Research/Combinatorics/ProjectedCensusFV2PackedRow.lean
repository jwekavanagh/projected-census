module
public import Research.Combinatorics.ProjectedCensusFV2FourTime
public import Research.Combinatorics.ProjectedCensusFV2BinaryInteger

@[expose] public section
namespace ProjectedCensusFV2PackedRow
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
open ProjectedCensusFV2BinaryInteger (halvesTime)
open ProjectedCensusFV2Uniform (encode)
open ProjectedCensusFV2Matrix (rows)

def image {m n : ℕ} (t : F m) (u : Vec n) : Vec (width m) :=
  ProjectedCensusFV2Semantic.pack (encode (base m)) (four (F := F m) m (modulus m) t u)

theorem packed (hm : NatTime x m) (hv : FT x v) (hz : Poly x (fun i => List.ofFn (z i)))
    {k : (i : α) → Fin (size (m i) * 4)} (hk : NatTime x (fun i => (k i).val)) :
    BitTime x (fun i => image (v i) (z i) (k i)) := by
  have h : NatTime x (fun i => (k i).val / 4) := by
    simpa only [Nat.div_div_eq_div_mul] using halvesTime (halvesTime hk)
  have r : NatTime x (fun i => (k i).val % 4) := by
    simp only [show ∀ u : ℕ, u % 4 = u - 4*(u/4) from fun u => by omega]
    exact diff hk (mul (fun _ => 4) _ (constant _ _) h)
  exact coordinateTime (j := fun i => (k i).divNat)
    (ProjectedCensusFV2FourTime.time hm hv hz (k := fun i => (k i).modNat) r) h

theorem basis (hn : NatTime x n) {b : (i : α) → Fin (n i)}
    (hb : NatTime x (fun i => (b i).val)) :
    Poly x (fun i => List.ofFn (identity (n i) (b i))) := by
  apply tab _ _ hn
  simp only [identity,Fin.ext_iff]
  exact ProjectedCensusFV2UnaryEq.equal _ _ (lift hb) (params_spec x n).1

theorem rowTime (hm : NatTime x m) (hn : NatTime x n) (hv : FT x v)
    {k : (i : α) → Fin (size (m i) * 4)} (hk : NatTime x (fun i => (k i).val)) :
    Poly x (fun i => List.ofFn (rows (n := n i) (image (v i)) (k i).val)) := by
  have lt (i : α) : (k i).val < width (m i) := (k i).isLt
  simp only [rows,lt,dite_true]
  apply tab _ _ hn
  exact packed (m := fun a : Index n => m a.val.1) (n := fun a : Index n => n a.val.1)
    (v := fun a : Index n => v a.val.1) (k := fun a : Index n => k a.val.1)
    (z := fun a : Index n => identity (n a.val.1) ⟨a.val.2,a.property⟩)
    (lift hm) (lift hv) (basis (n := fun a : Index n => n a.val.1)
      (b := fun a : Index n => ⟨a.val.2,a.property⟩) (lift hn) (params_spec x n).1) (lift hk)

end ProjectedCensusFV2PackedRow

#print axioms ProjectedCensusFV2PackedRow.image
#print axioms ProjectedCensusFV2PackedRow.packed
#print axioms ProjectedCensusFV2PackedRow.basis
#print axioms ProjectedCensusFV2PackedRow.rowTime
