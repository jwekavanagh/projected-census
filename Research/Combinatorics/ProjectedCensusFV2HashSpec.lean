module
public import Research.Combinatorics.ProjectedCensusFV2HashValue

@[expose] public section
namespace ProjectedCensusFV2HashSpec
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
open ProjectedCensusFV2Shift (mul unit)
open ProjectedCensusFV2FieldProduct (product powers)

open ProjectedCensusFV2Exact (dimension dimension_bounds hashes)
open ProjectedCensusFV2Explicit (family parameters)
open ProjectedCensusFV2Search (select)
open ProjectedCensusFV2Projection (truncate coordinateProjection)
open ProjectedCensusFV2Hash (hashMap seeds)
open ProjectedCensusFV2HashValue (eval)

def applySeed (d k : ℕ) (a c : Bits (dimension d k)) (u : Fin d → Bool) : Bits k :=
  let z := select (dimension d k)
  truncate (dimension_bounds d k).1 (mul z c (eval z a u))

theorem equal (d k : ℕ) (a c : Bits (dimension d k)) (u : Fin d → Bool) :
    let D := parameters d k
    letI := D.field
    hashMap (coordinateProjection D.coords (dimension_bounds d k).1) (a,c)
      (fun j => if u j then 1 else 0) = applySeed d k a c u := by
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
  have e (j : Fin d) : (if u j then (1 : D.F) else 0) * A^j.val =
      if u j then (mul z a)^[j.val] (unit (dimension d k)) else (0 : Bits (dimension d k)) := by
    cases h : u j
    · rw [ite_eq_right (by decide),zero_mul,ite_eq_right (by decide)]; rfl
    · exact (one_mul (A^j.val)).trans (p _)
  change coordinateProjection D.coords (dimension_bounds d k).1 (C * ∑ j : Fin d,
    (if u j then (1 : D.F) else 0) * A^j.val) = _
  simp only [e]
  rfl

theorem family_eq (d k : ℕ) :
    family d k = (seeds (parameters d k).index).map
      (fun i => applySeed d k i.1 i.2) := by
  unfold family hashes
  apply List.map_congr_left
  intro i _
  funext u
  exact equal d k i.1 i.2 u

end ProjectedCensusFV2HashSpec

#print axioms ProjectedCensusFV2HashSpec.applySeed
#print axioms ProjectedCensusFV2HashSpec.equal
#print axioms ProjectedCensusFV2HashSpec.family_eq
