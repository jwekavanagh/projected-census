module
public import Research.Combinatorics.ProjectedCensusFV2LayerCounts

@[expose] public section
namespace ProjectedCensusFV2LayerLoop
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
open ProjectedCensusFV2E (Reply prune grow decode mem_prune decode_width)
open ProjectedCensusFV2Search (Bits)
open ProjectedCensusFV2FieldWire (FieldTime word)
open ProjectedCensusFV2Exact (dimension dimension_bounds)
open ProjectedCensusFV8G (Verifier)
open ProjectedCensusFV2Explicit (parameters)
open ProjectedCensusFV2Bridge (coordinates answer Comparator)
open ProjectedCensusFV2TupleQueries (tuple)
open ProjectedCensusFV2HashSpec (applySeed)
open ProjectedCensusFV2SeedList (pairs code)
open ProjectedCensusFV2Search (select)
open ProjectedCensusFV2Projection (truncate coordinateProjection)
open ProjectedCensusFV2Hash (hashMap seeds embedBits replies)
open ProjectedCensusFV2HashValue (eval)
open ProjectedCensusFV2Shift (mul unit)
open ProjectedCensusFV2TupleClock (Costed comparator)
open ProjectedCensusFV2Exact (readBit)
open ProjectedCensusFV2SortedGrow (ordered)
variable {q r B : ℕ} {M : Table q r} {d k j : α → ℕ}
open ProjectedCensusFV2PrefixHash (partialHash bitsAt response)
open ProjectedCensusFV2EveryTime (inputs)
open ProjectedCensusFV2PruneTime (keep unequal)
open ProjectedCensusFV2EncodedLoop (transform)
open ProjectedCensusFV2ReplyTable (Record Seed encodeRecord records answers passes)
open ProjectedCensusFV2PruneTime (pruneTime)
open ProjectedCensusFV2SortedGrow (growTime)
open ProjectedCensusFV2Projection (coordinate_card coordinateProjection_surjective)
open ProjectedCensusFV2Masks (Excludes envelope feasible)
open ProjectedCensusFV2Hash (spread faithful all_seeds seed_count)
open ProjectedCensusFV2Exact (candidates candidates_spec)

open ProjectedCensusFV2LayerSpec (layers resultList card)
open ProjectedCensusFV2IterationData (iterate fields context)
open ProjectedCensusFV2UnaryMath (mul power)

theorem useTable (s : α → Verifier) (C : α → Comparator)
    (hd : NatTime x d) (hk : NatTime x k) (hp : NatTime x (fun i => 2^k i))
    (hj : NatTime x j) (pos : ∀ i, j i ≠ 0) (S : α → Finset Word)
    (ht : Poly x (fun i => serialize ((records (s i) (d i) (k i) (j i) (C i)).map encodeRecord)))
    (hS : Poly x (fun i => serialize (ordered (S i)))) :
    Poly x (fun i => serialize (ordered (prune (answers (s i) (d i) (k i) (C i) (j i)) (S i)))) := by
  let l := fun i => records (s i) (d i) (k i) (j i) (C i)
  let t := fun i => serialize ((l i).map encodeRecord)
  let y := fun i => entry (x i) ++ t i
  refine thenRun (pair (ident x) ht) ?_
  have u := first x t
  apply pruneTime (β := fun i => Bits (k i)) _ S (thenRun u hS)
  have eq (i : α) (w : Word) : keep (α := α) (β := fun i => Bits (k i)) (i := i)
      (answers (s i) (d i) (k i) (C i) (j i)) w =
      (l i).all (passes (j i) w) :=
    ProjectedCensusFV2ReplyTable.agrees _ _ _ _ (pos i) _ _
  simp only [eq]
  exact ProjectedCensusFV2CachedPrune.check (d := fun a : α × Word => d a.1) (k := fun a => k a.1)
    (environment (thenRun u hd)) (environment (thenRun u hk)) (environment (thenRun u hp))
    (environment (thenRun u hj)) (fun a => l a.1) (environment (second x t)) (element y)

def batch (s : Verifier) (k : ℕ) (C : Comparator) (j : ℕ) :=
  serialize ((records s j k j C).map encodeRecord)

theorem compute (s : α → Verifier) (C : α → Comparator)
    (hd : NatTime x d) (hk : NatTime x k) (hp : NatTime x (fun i => 2^k i))
    (pos : ∀ i, 1 ≤ k i)
    (h : Poly (params x d) (fun a => batch (s a.val.1) (k a.val.1) (C a.val.1) (a.val.2+1))) :
    Poly x (fun i => serialize (resultList (s i) (k i) (C i) (d i))) := by
  let R := fun i => layers (s i) (k i) (C i)
  let st := fun i j => serialize (resultList (s i) (k i) (C i) j)
  have two : NatTime x (fun _ => 2) := constant _ _
  have pad := mul _ _ (mul _ _ two (power _ hp 2)) (plus _ _ (mul _ _ two hd) two)
  have start : Poly x (fun i => st i 0) := by
    simp only [st,resultList,ordered,decode,Finset.sort_singleton]
    exact constant _ _
  apply iterate d st _ hd start pad
  · intro i j hj
    apply (ProjectedCensusFV2DecodeSize.storage _ (d i) ?_).trans
    · simp only [encodeNat,List.length_append,List.length_replicate,List.length_singleton]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (card _ _ _ (pos i) j).le) _
    · intro w hw
      simp only [resultList,ordered,Finset.mem_sort] at hw
      exact (decode_width _ _ _ hw).le.trans hj
  let S := fun a : Index d => decode (R a.val.1) a.val.2
  obtain ⟨t,u⟩ := fields x d st
  have g := growTime S (fun a => a.val.2) (fun a => decode_width _ _) u
  have j := plus _ (fun _ => 1) t (constant _ _)
  have ht := thenRun (concat t (context (ident x))) h
  exact useTable (k := fun a : Index d => k a.val.1) (fun a => s a.val.1)
    (fun a => C a.val.1) j (context hk) (context hp) j (fun _ => Nat.succ_ne_zero _)
    (fun a => grow (S a)) ht g

end ProjectedCensusFV2LayerLoop

#print axioms ProjectedCensusFV2LayerLoop.useTable
#print axioms ProjectedCensusFV2LayerLoop.batch
#print axioms ProjectedCensusFV2LayerLoop.compute
