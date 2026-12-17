module
public import Research.Combinatorics.ProjectedCensusFV2ForcedResponse

@[expose] public section
namespace ProjectedCensusFV2CoverTime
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

open ProjectedCensusFV8G (Verifier acceptB Accept acceptB_spec)
open ProjectedCensusFV2UnaryMath (mul power)
variable {m t j : α → ℕ} {u : α → Word}
open ProjectedCensusFV2ForcedBits
variable {s : (i : α) → Batch (t i)}
open ProjectedCensusFV2JointQuery (Input predicate instanceBits test affine)
open ProjectedCensusFV2Masks (SAT)
open ProjectedCensusFV2JointSAT (Compiler bound truth)
open ProjectedCensusFV2Search (select vectors)
open ProjectedCensusFV2SeedList (pairs code)
open ProjectedCensusFV2Bridge (coordinates Inputs answer Comparator)
open ProjectedCensusFV2Appendix (field cap cap_spec)
open ProjectedCensusFV2Masks (Excludes)
open ProjectedCensusFV2Projection (truncate)
variable {k : α → ℕ}
open ProjectedCensusFV2ForcedCover (tuple reply cover)
open ProjectedCensusFV2ModulusTime (selectTime)
open ProjectedCensusFV2EveryTime (inputs)
variable {C : α → Comparator} {p : (i : α) → Bits (t i) × Bits (t i)}
open ProjectedCensusFV2ForcedTupleTime (Prepared move)
open ProjectedCensusFV2AffineFilter (passes formula filterTime)
open ProjectedCensusFV2TupleClock (Costed comparator)
open ProjectedCensusFV2ModulusTime (Points outer inner)

open ProjectedCensusFV2ForcedResponse (Responsive test moveC)

theorem candidate (R : Compiler) (h : Prepared x m t k s) (le : ∀ i, k i ≤ t i)
    (hc : Responsive x C) {y : (i : α) → Bits (t i)} (hy : FieldTime x y) :
    BitTime x (fun i => passes (le i) (reply R (C i) (m i) (s i) (le i)) (y i)) := by
  let β := fun i => Bits (t i) × Bits (t i)
  let enc := fun (i : α) (p : β i) => code p
  have u : Poly (inputs x enc) (x ∘ Sigma.fst) :=
    first (fun q : Sigma β => x q.1) (fun q => enc q.1 q.2)
  have v : Poly (inputs x enc) (fun q => code q.2) :=
    second (fun q : Sigma β => x q.1) (fun q => enc q.1 q.2)
  apply ProjectedCensusFV2EveryTime.all (β := β) (fun i => pairs (t i)) enc _
    (ProjectedCensusFV2SeedList.table h.2.1 h.2.2.2.1)
  exact test (p := fun q : Sigma β => q.2) (y := fun q => y q.1) R (move h Sigma.fst u)
    (fun q => le q.1) (moveC hc Sigma.fst u) v (thenRun u (reindex hy Sigma.fst))

theorem time (R : Compiler) (h : Prepared x m t k s) (ht : ∀ i, 0 < t i)
    (le : ∀ i, k i ≤ t i) (hc : Responsive x C) :
    Poly x (fun i => serialize ((cover R (C i) (m i) (s i) (ht i) (le i)).map word)) := by
  simp only [formula]
  apply filterTime (β := fun i => Bits (t i)) (fun i => vectors (t i)) (fun _ => word) _
    (ProjectedCensusFV2CubeTime.build h.2.1 h.2.2.2.1)
  have u := outer t (ident x)
  exact candidate (y := fun q : Points t => q.2) R (move h Sigma.fst u)
    (fun q => le q.1) (moveC hc Sigma.fst u) (inner x t)

end ProjectedCensusFV2CoverTime

#print axioms ProjectedCensusFV2CoverTime.candidate
#print axioms ProjectedCensusFV2CoverTime.time
