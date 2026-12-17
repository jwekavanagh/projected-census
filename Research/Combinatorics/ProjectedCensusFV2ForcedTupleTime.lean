module
public import Research.Combinatorics.ProjectedCensusFV2ForcedCover

@[expose] public section
namespace ProjectedCensusFV2ForcedTupleTime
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

theorem list (t : α → ℕ) (f : (i : α) → Fin (t i) → Word) (ht : NatTime x t)
    (h : Poly (params x t) (fun a => f a.val.1 ⟨a.val.2,a.property⟩)) :
    Poly x (fun i => serialize (List.ofFn (f i))) := by
  let g := fun i j => if h : j < t i then f i ⟨j,h⟩ else []
  have e (i : α) : List.ofFn (f i) = (List.range (t i)).map (g i) := by
    apply List.ext_getElem
    · simp
    intro j hj _
    have lt : j < t i := by simpa using hj
    simp [g,lt]
  simp only [e]
  apply ProjectedCensusFV2TupleQueries.listRange t g ht
  simp only [g,fun a : Index t => a.property,dite_true]
  exact h

def Prepared (x : α → Word) (m t k : α → ℕ) (s : (i : α) → Batch (t i)) :=
  NatTime x m ∧ NatTime x t ∧ NatTime x k ∧ NatTime x (fun i => 2^t i) ∧
    Poly x (fun i => stream (m i) (s i))

theorem move (h : Prepared x m t k s) {β : Type} (r : β → α) {y : β → Word}
    (hy : Poly y (x ∘ r)) :
    Prepared y (m ∘ r) (t ∘ r) (k ∘ r) (fun i => s (r i)) :=
  ⟨thenRun hy (reindex h.1 r),thenRun hy (reindex h.2.1 r),
    thenRun hy (reindex h.2.2.1 r),thenRun hy (reindex h.2.2.2.1 r),
    thenRun hy (reindex h.2.2.2.2 r)⟩

theorem time (R : Compiler) (h : Prepared x m t k s) (le : ∀ i, k i ≤ t i)
    (hp : Poly x (fun i => code (p i))) :
    Poly x (fun i => serialize (tuple R (m i) (s i) (le i) (p i))) := by
  let a := fun i => word (p i).1
  let b := fun i => word (p i).2
  have hz := selectTime h.2.1 h.2.2.2.1
  have body := pair hz (pair (thenRun hp (first a b)) (pair (thenRun hp (second a b)) h.2.2.2.2))
  apply list k _ h.2.2.1
  have u := concat (lift (n := k) h.2.1) (concat (lift h.1)
    (concat (params_spec x k).1 (lift body)))
  exact thenRun u (applyTime _ R.time)

end ProjectedCensusFV2ForcedTupleTime

#print axioms ProjectedCensusFV2ForcedTupleTime.list
#print axioms ProjectedCensusFV2ForcedTupleTime.Prepared
#print axioms ProjectedCensusFV2ForcedTupleTime.move
#print axioms ProjectedCensusFV2ForcedTupleTime.time
