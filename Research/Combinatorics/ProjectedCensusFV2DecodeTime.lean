module
public import Research.Combinatorics.ProjectedCensusFV2DecodeSize

@[expose] public section
namespace ProjectedCensusFV2DecodeTime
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

open ProjectedCensusFV2DecodeSize (live limit finalList)
open ProjectedCensusFV2IterationData (iterate fields context)
open ProjectedCensusFV2UnaryMath (mul power)
open ProjectedCensusFV2Exact (candidates)

theorem compute (h : Costed M B) (s : α → Verifier) (hs : Poly x (fun i => encode (s i) (d i)))
    (hd : NatTime x d) (hk : NatTime x k) (hp : NatTime x (fun i => 2^k i))
    (pos : ∀ i, 1 ≤ k i) :
    Poly x (fun i => serialize (candidates (s i) (d i) (k i) (parameters (d i) (k i))
      (coordinates (k i) (answer (comparator M B))))) := by
  let C := comparator M B
  let R := fun i => answers (s i) (d i) (k i) C
  let st := fun i j => serialize (live (s i) (d i) (k i) C j)
  have two : NatTime x (fun _ => 2) := constant _ _
  have pad := mul _ _ (mul _ _ two (power _ hp 2)) (plus _ _ (mul _ _ two hd) two)
  have start : Poly x (fun i => st i 0) := by
    simp only [st,live,ordered,decode,Finset.sort_singleton]
    exact constant _ _
  simp only [← finalList]
  apply iterate d st _ hd start pad (fun i => limit _ _ _ _ (pos i))
  let S := fun a : Index d => decode (R a.val.1) a.val.2
  obtain ⟨t,u⟩ := fields x d st
  have g := growTime S (fun a => a.val.2) (fun a => decode_width _ _) u
  have j := plus _ (fun _ => 1) t (constant _ _)
  exact ProjectedCensusFV2CachedPrune.step (d := fun a : Index d => d a.val.1)
    (k := fun a => k a.val.1) h (fun a => s a.val.1)
    (context hs) (context hd) (context hk) (context hp) j (fun _ => Nat.succ_ne_zero _)
    (fun a => grow (S a)) g

end ProjectedCensusFV2DecodeTime

#print axioms ProjectedCensusFV2DecodeTime.compute
