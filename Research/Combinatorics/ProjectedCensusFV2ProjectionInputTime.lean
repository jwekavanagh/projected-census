module
public import Research.Combinatorics.ProjectedCensusFV2BaseTime

@[expose] public section
namespace ProjectedCensusFV2ProjectionInputTime

open ProjectedCensusFV2WireCodec
open ProjectedCensusFV2PolyLoop
open ProjectedCensusFV2BitTab
open ProjectedCensusFV2BaseTime
open ProjectedCensusFV2Uniform (size)
open ProjectedCensusFV2Search (Bits)
open Research.ProjectedCensus.BinaryLinear

variable {α : Type} {x : α → Word}
variable {m : α → ℕ}

/-- The representation uses exactly the selected base-field
dimension, rather than an abstract encoding of unknown size. -/
theorem repr_length {m : ℕ} (a : F m) :
    (reprF a).length = size m := by
  exact ProjectedCensusFV2FieldWire.length a

/-- A computed base-field element exposes its dimension
within the same polynomial-time machine model. -/
theorem fieldWidth {v : (i : α) → F (m i)}
    (hv : FT x v) :
    NatTime x (fun i => size (m i)) := by
  exact ProjectedCensusFV2FieldWire.width
    (b := fun i => size (m i))
    (v := fun i => v i) hv

/-- Convert a computed Boolean into the corresponding
zero or one of the selected base field. -/
theorem fromBit {b : α → Bool}
    (hm : NatTime x m)
    (hb : BitTime x b) :
    FT x (fun i => if b i then (1 : F (m i)) else 0) := by
  have e (i : α) :
      reprF (if b i then (1 : F (m i)) else 0) =
        if b i then reprF (1 : F (m i))
        else reprF (0 : F (m i)) := by
    cases b i <;> rfl
  simp only [FT, e]
  exact ProjectedCensusFV2WordOps.conditional hb
    (ProjectedCensusFV2BaseTime.one hm)
    (ProjectedCensusFV2BaseTime.zero hm)

/-- The exact coefficient function used by Construct.four
is polynomial-time computable whenever its binary input
coordinate is polynomial-time computable. -/
theorem binaryInput {n : α → ℕ}
    {v : (i : α) → Vec (n i)}
    {j : α → ℕ}
    (hm : NatTime x m)
    (hb : BitTime x (fun i => extend (v i) (j i))) :
    FT x (fun i =>
      ProjectedCensusFV2Construct.input
        (F (m i)) (v i) (j i)) := by
  simpa only [ProjectedCensusFV2Construct.input] using
    (fromBit (m := m)
      (b := fun i => extend (v i) (j i)) hm hb)

/-- Recover a specified coordinate of a computed base-field
element, with the coordinate supplied computationally. -/
theorem coordinateTime
    {v : (i : α) → F (m i)}
    {j : (i : α) → Fin (size (m i))}
    (hv : FT x v)
    (hj : NatTime x (fun i => (j i).val)) :
    BitTime x (fun i =>
      ProjectedCensusFV2Exact.bit (v i (j i))) := by
  exact ProjectedCensusFV2FieldWire.coord
    (b := fun i => size (m i))
    (v := fun i => v i) hv hj

end ProjectedCensusFV2ProjectionInputTime

#print axioms ProjectedCensusFV2ProjectionInputTime.repr_length
#print axioms ProjectedCensusFV2ProjectionInputTime.fieldWidth
#print axioms ProjectedCensusFV2ProjectionInputTime.fromBit
#print axioms ProjectedCensusFV2ProjectionInputTime.binaryInput
#print axioms ProjectedCensusFV2ProjectionInputTime.coordinateTime