module
public import Research.Combinatorics.ProjectedCensusFV2PackedRow

@[expose] public section
namespace ProjectedCensusFV2RawTime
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
open ProjectedCensusFV2PackedRow (image rowTime)
open ProjectedCensusFV2Matrix (rows)
open ProjectedCensusFV2Uniform (tables)

def block {n : ℕ} (p : ℕ) (r : ℕ → Vec n) :=
  serialize ((List.range p).map fun j => List.ofFn (r j))

theorem widthTime (hm : NatTime x m) : NatTime x (fun i => width (m i)) :=
  mul _ (fun _ => 4) (dims hm).1 (constant _ _)

theorem oneBlock (hm : NatTime x m) (hn : NatTime x n) (hv : FT x v) :
    Poly x (fun i => block (width (m i)) (rows (n := n i) (image (v i)))) := by
  apply listRange _ _ (widthTime hm)
  exact rowTime (m := fun a : Index (fun i => width (m i)) => m a.val.1)
    (n := fun a => n a.val.1) (v := fun a => v a.val.1)
    (k := fun a => ⟨a.val.2,a.property⟩)
    (lift hm) (lift hn) (lift hv) (params_spec x _).1

theorem order (m : ℕ) : List.ofFn (base m).index = elems m :=
  ProjectedCensusFV2SeedList.order_eq (size m)

theorem tables_eq (m n : ℕ) :
    tables m n = (elems m).map (fun t => rows (n := n) (image t)) := by
  unfold tables ProjectedCensusFV2Uniform.maps
  rw [order]
  rfl

theorem time (hm : NatTime x m) (hn : NatTime x n) :
    Poly x (fun i => serialize ((tables (m i) (n i)).map (block (width (m i))))) := by
  simp only [tables_eq,List.map_map,Function.comp_def]
  exact ProjectedCensusFV2EncodedLoop.transform (β := fun i => F (m i))
    (fun i => elems (m i)) (fun _ => reprF)
    (fun i t => block (width (m i)) (rows (n := n i) (image t)))
    (listTime hm) (oneBlock (m := fun a : Point m => m a.1)
      (n := fun a => n a.1) (v := fun a => a.2) (up m hm) (up m hn) (valTime x m))

end ProjectedCensusFV2RawTime

#print axioms ProjectedCensusFV2RawTime.block
#print axioms ProjectedCensusFV2RawTime.widthTime
#print axioms ProjectedCensusFV2RawTime.oneBlock
#print axioms ProjectedCensusFV2RawTime.order
#print axioms ProjectedCensusFV2RawTime.tables_eq
#print axioms ProjectedCensusFV2RawTime.time
