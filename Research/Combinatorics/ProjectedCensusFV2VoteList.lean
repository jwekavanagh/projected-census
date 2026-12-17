module
public import Research.Combinatorics.ProjectedCensusFV2VoteTime

@[expose] public section
namespace ProjectedCensusFV2VoteList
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

open ProjectedCensusFV2VoteTime
variable {r : Reduction Word Word} {sel : Word → Word → Word}

theorem generated (t : PolyBinary sel)
    (hq : Time 1 (fun w => serialize (r.queries w)))
    (hr : PolyBinary (fun w a => [r.rule w a]))
    (xs : α → List Word) (h : Poly x (fun i => serialize (xs i))) :
    Poly x (fun i => serialize (vectors sel r (xs i))) := by
  let n := fun i => ((xs i).flatMap r.queries).length+1
  let f := fun i j => (xs i).map (evaluate r (guess sel ((xs i).flatMap r.queries) j))
  have hn : Poly x (fun i => encodeNat (n i)) :=
    plus (fun i => ((xs i).flatMap r.queries).length) (fun _ => 1)
      (ProjectedCensusFV2ListScan.length _ (queriesTime hq xs h)) (constant _ _)
  obtain ⟨j,z⟩ := params_spec x n
  have u := roundTime t hq hr (fun a : Index n => xs a.val.1) (fun a => a.val.2)
    (thenRun z (reindex h (fun a : Index n => a.val.1))) j
  have v := generate n (fun i m => emit (f i m)) hn
    (concat (constant _ [true]) (thenRun u (escape _)))
  apply pack
  simpa only [vectors,data,List.flatMap_map,Function.comp_def,row,n,f] using v

theorem gap (H b k : ℕ) (p : ProjectedCensusFV2Selector.schedule H b ≤ k) :
    k*(H+2)^b+1 < 2^k := by
  let t := ProjectedCensusFV2Selector.schedule H b
  have base : t*(H+2)^b+1 < 2^t := by
    refine lt_of_le_of_lt ?_ (ProjectedCensusFV2Selector.enough (max H (b+1)) b (by omega))
    exact Nat.add_le_add (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.add_le_add_right (le_max_left _ _) _) _)) le_rfl
  have pos : 0 < t := by
    unfold t ProjectedCensusFV2Selector.schedule ProjectedCensusFV2Selector.arity
    positivity
  induction k, p using Nat.le_induction with
  | base => exact base
  | succ k hk ih =>
    have := Nat.mul_le_mul_right ((H+2)^b) (show 1 ≤ k from pos.trans_le hk)
    rw [Nat.one_mul] at this
    rw [Nat.succ_mul,pow_succ]
    omega

end ProjectedCensusFV2VoteList

#print axioms ProjectedCensusFV2VoteList.generated
#print axioms ProjectedCensusFV2VoteList.gap
