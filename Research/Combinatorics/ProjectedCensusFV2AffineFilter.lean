module
public import Research.Combinatorics.ProjectedCensusFV2ForcedTupleTime

@[expose] public section
namespace ProjectedCensusFV2AffineFilter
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

def passes {t k : ℕ} (le : k ≤ t) (ans : Bits t × Bits t → Bits k) (v : Bits t) :=
  (pairs t).all fun p => decide (truncate le (affine (select t) p.1 p.2 v) ≠ ans p)

theorem formula {t k m : ℕ} (R : Compiler) (C : Comparator) (s : Batch t)
    (ht : 0 < t) (le : k ≤ t) :
    cover R C m s ht le = (vectors t).filter (passes le (reply R C m s le)) := by
  let ans := reply R C m s le
  have e : ProjectedCensusFV2Hash.seeds (field t ht).index = pairs t := by
    change ProjectedCensusFV2Hash.seeds (ProjectedCensusFV2Explicit.order t) = _
    simp only [ProjectedCensusFV2Hash.seeds,pairs,ProjectedCensusFV2SeedList.order_eq]
  unfold cover ProjectedCensusFV2Affine.cover
  rw [e]
  let D := field t ht
  let _ := D.field
  let _ := D.finite
  let _ := D.dec
  let rs := (pairs t).map (fun p =>
    (ProjectedCensusFV2Hash.affine (ProjectedCensusFV2Projection.coordinateProjection D.coords le) p,ans p))
  let S := ProjectedCensusFV2E.prune rs Finset.univ
  have test (v : D.F) : decide (v ∈ S) = passes le ans v := by
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq,S,rs,ProjectedCensusFV2E.mem_prune,Finset.mem_univ,true_and,
      passes,List.all_eq_true]
    constructor
    · intro h p hp
      exact h _ (List.mem_map_of_mem hp)
    · intro h r hr
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
      exact h p hp
  change (((List.ofFn (ProjectedCensusFV2Explicit.order t)).filter
    (fun v => decide (v ∈ S))).map id) = _
  rw [List.map_id,ProjectedCensusFV2SeedList.order_eq]
  exact congrArg (fun f => (vectors t).filter f) (funext test)

theorem filterTime {β : α → Type} (l : (i : α) → List (β i)) (enc : (i : α) → β i → Word)
    (f : (i : α) → β i → Bool) (hl : Poly x (fun i => serialize ((l i).map (enc i))))
    (h : BitTime (inputs x enc) (fun a => f a.1 a.2)) :
    Poly x (fun i => serialize (((l i).filter (f i)).map (enc i))) := by
  obtain ⟨p,hp,e⟩ := ProjectedCensusFV2EveryTime.predicate enc f h
  have u := filtered _ p hl hp
  have eq (i : α) : ((l i).map (enc i)).filter (p i) =
      ((l i).filter (f i)).map (enc i) := by
    rw [List.filter_map]
    simp only [Function.comp_def,e]
  simp only [eq] at u
  exact u

end ProjectedCensusFV2AffineFilter

#print axioms ProjectedCensusFV2AffineFilter.passes
#print axioms ProjectedCensusFV2AffineFilter.formula
#print axioms ProjectedCensusFV2AffineFilter.filterTime
