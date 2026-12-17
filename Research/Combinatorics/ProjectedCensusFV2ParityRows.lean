module
public import Research.Combinatorics.ProjectedCensusFV2MaskTime

@[expose] public section
namespace ProjectedCensusFV2ParityRows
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



open ProjectedCensusFV2EveryTime (inputs)
open ProjectedCensusFV2EncodedLoop (expand transform)
open ProjectedCensusFV2Exact (dimension)
open ProjectedCensusFV2Explicit (order parameters family)
open ProjectedCensusFV2Search (vectors vectors_length)
open ProjectedCensusFV2ModulusTime (Points outer inner)
open ProjectedCensusFV2Hash (seeds)
open ProjectedCensusFV2HashSpec (applySeed family_eq)
open ProjectedCensusFV2CubeTime (build)

open ProjectedCensusFV2MaskTime (codes coeff maskTime)
open ProjectedCensusFV2Projection (coordinateProjection)
open ProjectedCensusFV2Exact (dimension_bounds readBit)
open ProjectedCensusFV2Shift (mul unit)
open ProjectedCensusFV2Search (select)
open ProjectedCensusFV2Masks (mask)

def wires (d k : ℕ) (a c : Bits (dimension d k)) (l j : ℕ) :=
  let D := parameters d k
  letI := D.field
  (ProjectedCensusFV2Masks.row (coordinateProjection D.coords (dimension_bounds d k).1)
    (a,c) (readBit l) j).wires

theorem wires_eq (d k : ℕ) (a c : Bits (dimension d k)) (l j : ℕ) (hl : l < k) :
    wires d k a c l j = mask (coeff (select (dimension d k)) a c l) j := by
  let D := parameters d k
  let _ := D.field
  let A : D.F := a
  let C : D.F := c
  let z := select (dimension d k)
  have p (n : ℕ) : A^n = (mul z a)^[n] (unit (dimension d k)) := by
    induction n with
    | zero => rw [pow_zero]; rfl
    | succ n ih =>
      rw [pow_succ',ih,Function.iterate_succ_apply']
      rfl
  change mask (fun t => readBit l
    (coordinateProjection D.coords (dimension_bounds d k).1 (C * A^t))) j = _
  apply congrArg (fun f => mask f j)
  funext t
  rw [p,coeff,readBit,readBit,dite_eq_left hl,dite_eq_left (hl.trans_le (dimension_bounds d k).1)]
  rfl

theorem time {d k j l : α → ℕ} (hd : NatTime x d) (hk : NatTime x k)
    (hp : NatTime x (fun i => 2^k i)) (hj : NatTime x j) (hl : NatTime x l)
    (lt : ∀ i, l i < k i) (a c : (i : α) → Bits (dimension (d i) (k i)))
    (ha : FieldTime x a) (hc : FieldTime x c) :
    Poly x (fun i => codes (wires (d i) (k i) (a i) (c i) (l i) (j i))) := by
  obtain ⟨hm,hn⟩ := ProjectedCensusFV2SeedTime.dims hd hk hp
  simp only [fun i => wires_eq (d i) (k i) (a i) (c i) (l i) (j i) (lt i)]
  exact maskTime (ProjectedCensusFV2ModulusTime.selectTime hm hn) ha hc hl hj

end ProjectedCensusFV2ParityRows

#print axioms ProjectedCensusFV2ParityRows.wires
#print axioms ProjectedCensusFV2ParityRows.wires_eq
#print axioms ProjectedCensusFV2ParityRows.time
