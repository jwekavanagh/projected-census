module
public import Research.Combinatorics.ProjectedCensusFV2AvoidStep

public import Research.Combinatorics.ProjectedCensusFV2Logarithm
@[expose] public section
namespace ProjectedCensusFV2AvoidTime
open ProjectedCensusFV2Triple ProjectedCensusFV2WireCodec ProjectedCensusFV2Time
open ProjectedCensusFV2Transducer
open ProjectedCensusFV2Envelope (Bound num input entry)
open ProjectedCensusFV2PolyLoop
open ProjectedCensusFV8C (encodeNat)
open ProjectedCensusFV8F (msbValue)
open ProjectedCensusFV2Stream (scan)
open ProjectedCensusFV2PairPoly
open ProjectedCensusFV8G (word word_length word_value)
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
open ProjectedCensusFV2Selector (Reduction Selects evaluate)
open ProjectedCensusFV2Choice (PolyBinary)
open ProjectedCensusFV2Vote

open ProjectedCensusFV2Avoid (keep bit matchesBit path)
open ProjectedCensusFV2AvoidStep (state advance)
open ProjectedCensusFV2TupleClock (entry_length)

theorem kept (l : List Word) (b : Bool) : (serialize (keep b l)).length ≤ (serialize l).length := by
  unfold keep
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    cases e : matchesBit b a <;>
      simp only [List.filter_cons,e,Bool.false_eq_true,ite_false,ite_true,List.map_cons,
        serialize,List.length_cons,List.length_append,entry_length,List.length_tail] <;> omega

theorem bound (l : List Word) (j : ℕ) :
    (serialize (path l j).2).length ≤ (serialize l).length := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact (kept (path l j).2 _).trans ih

theorem avoid (l : α → List Word) (n : α → ℕ)
    (h : Poly x (fun i => serialize (l i))) (hn : Poly x (fun i => encodeNat (n i))) :
    Poly x (fun i => (path (l i) (n i)).1) := by
  have u := bounded n (fun i j => state (path (l i) j)) (2*input)
    (by
      intro i j hj
      change _ ≤ 2*(encodeNat (n i) ++ state (path (l i) 0)).length
      have := bound (l i) j
      simp only [state,entry_length,List.length_append,ProjectedCensusFV2Avoid.length,
        encodeNat,List.length_replicate,List.length_singleton]
      rw [show (path (l i) 0).2 = l i from rfl]; omega)
    (advance (α := Index n) (fun a => path (l a.val.1) a.val.2))
  have init := pair (constant x []) h
  exact thenRun (thenRun (concat hn init) u)
    (first (fun i => (path (l i) (n i)).1) (fun i => serialize (path (l i) (n i)).2))

end ProjectedCensusFV2AvoidTime

#print axioms ProjectedCensusFV2AvoidTime.kept
#print axioms ProjectedCensusFV2AvoidTime.bound
#print axioms ProjectedCensusFV2AvoidTime.avoid
