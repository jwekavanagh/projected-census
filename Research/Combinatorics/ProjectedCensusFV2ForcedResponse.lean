module
public import Research.Combinatorics.ProjectedCensusFV2AffineFilter

@[expose] public section
namespace ProjectedCensusFV2ForcedResponse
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

def Responsive (x : α → Word) (C : α → Comparator) :=
  ∀ {β : Type} (r : β → α) {y : β → Word} (l : β → Inputs) (k : β → ℕ),
    Poly y (x ∘ r) → Poly y (fun i => serialize (l i)) → (∀ i, (l i).length = k i) →
      FieldTime (b := k) y (fun i => coordinates (k i) (answer (C (r i))) (l i))

theorem moveC (h : Responsive x C) {β : Type} (r : β → α) {y : β → Word}
    (hy : Poly y (x ∘ r)) : Responsive y (C ∘ r) :=
  fun {_} z {_} l k g => h (r ∘ z) l k (thenRun g (reindex hy z))

variable {q l B : ℕ} {M : Table q l}

theorem plain (x : α → Word) (h : Costed M B) :
    Responsive x (fun _ => comparator M B) :=
  fun {_} _ {_} l k _ g e => ProjectedCensusFV2CompareTime.response h l k e g

theorem tagged {H : α → ℕ} (h : Costed M B) (ht : NatTime x H) :
    Responsive x (fun i => ProjectedCensusFV2TaggedTime.tagged (comparator M B) (H i)) :=
  fun {_} r {_} l _ g u e => ProjectedCensusFV2TaggedTime.call h l (thenRun g (reindex ht r)) e u

theorem test (R : Compiler) (h : Prepared x m t k s) (le : ∀ i, k i ≤ t i)
    (hc : Responsive x C) (hp : Poly x (fun i => code (p i)))
    {y : (i : α) → Bits (t i)} (hy : FieldTime x y) :
    BitTime x (fun i => decide (truncate (le i) (affine (select (t i)) (p i).1 (p i).2 (y i)) ≠
      reply R (C i) (m i) (s i) (le i) (p i))) := by
  let a := fun i => word (p i).1
  let b := fun i => word (p i).2
  have hz := selectTime h.2.1 h.2.2.2.1
  have u := ProjectedCensusFV2FieldProduct.product (v := fun i => (p i).1)
    hz (thenRun hp (first a b)) hy
  have v := ProjectedCensusFV2FieldWire.add (w := fun i => (p i).2) u (thenRun hp (second a b))
  have r := ProjectedCensusFV2ForcedTupleTime.time R h le hp
  exact ProjectedCensusFV2PruneTime.unequal
    (ProjectedCensusFV2HashValue.truncateTime le h.2.2.1 v)
    (hc id _ k (ident x) r (fun _ => List.length_ofFn))

end ProjectedCensusFV2ForcedResponse

#print axioms ProjectedCensusFV2ForcedResponse.Responsive
#print axioms ProjectedCensusFV2ForcedResponse.moveC
#print axioms ProjectedCensusFV2ForcedResponse.plain
#print axioms ProjectedCensusFV2ForcedResponse.tagged
#print axioms ProjectedCensusFV2ForcedResponse.test
