module
public import Research.Combinatorics.ProjectedCensusFV2TaggedTime

@[expose] public section
namespace ProjectedCensusFV2ExactLoop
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
open ProjectedCensusFV2Bridge (Inputs common)
open ProjectedCensusFV2Masks (pad padded ExactAt)
open ProjectedCensusFV2Envelope (bits)
open ProjectedCensusFV2UnaryMath (mul power)
open ProjectedCensusFV2ConvolutionTime (diff)
open ProjectedCensusFV2LayerSpec (layers resultList)
open ProjectedCensusFV2LayerLoop (batch)
variable {H : α → ℕ}

open ProjectedCensusFV2TaggedTime (tagged)
open ProjectedCensusFV2LayerMachine (repartition)
theorem build (h : Costed M B) (ht : NatTime x H) (s : α → Verifier) (hs : Poly x (fun i => encode (s i) (d i)))
    (hd : NatTime x d) (hk : NatTime x k) (hp : NatTime x (fun i => 2^k i))
    (hj : NatTime x j) :
    Poly x (fun i => serialize ((records (s i) (d i) (k i) (j i) (tagged (comparator M B) (H i))).map encodeRecord)) := by
  let m := fun i => dimension (d i) (k i)
  let P := Σ i, Seed (d i) (k i)
  let a := fun r : P => word r.2.1
  let c := fun r : P => word r.2.2
  let y := fun r : P => x r.1
  let t := fun r : P => code r.2
  have up {z : α → Word} (g : Poly x z) :
      Poly (fun r : P => entry (y r) ++ t r) (fun r => z r.1) :=
    thenRun (first y t) (reindex g Sigma.fst)
  obtain ⟨hm,hn⟩ := ProjectedCensusFV2SeedTime.dims hd hk hp
  simp only [records,List.map_map,Function.comp_def,encodeRecord]
  apply transform (fun i => pairs (m i)) (fun _ => code) _ (ProjectedCensusFV2SeedList.table hm hn)
  have u := ProjectedCensusFV2TupleQueries.build (d := fun r : P => d r.1)
    (k := fun r => k r.1) (fun r => s r.1) (up hs) (up hd) (up hk) (up hp) (up hj)
    (fun r => r.2.1) (fun r => r.2.2)
    (thenRun (second y t) (first a c)) (thenRun (second y t) (second a c))
  have v := ProjectedCensusFV2TaggedTime.call (k := fun r : P => k r.1) h _ (up ht)
    (by intro i; simp [tuple,ProjectedCensusFV2Masks.queries]) u
  exact pair (second y t) v

theorem uniform (h : Costed M B) (s : α → Verifier)
    (hs : Poly x (fun i => encode (s i) (d i))) (hd : NatTime x d) (ht : NatTime x H)
    (hk : NatTime x k) (hp : NatTime x (fun i => 2^k i)) (pos : ∀ i, 1 ≤ k i) :
    Poly x (fun i => serialize (resultList (s i) (k i) (tagged (comparator M B) (H i)) (d i))) := by
  refine ProjectedCensusFV2LayerLoop.compute s (fun i => tagged (comparator M B) (H i))
    hd hk hp pos ?_
  have t := (params_spec x d).1
  have j := plus _ (fun _ => 1) t (constant _ _)
  have g := repartition (fun v : Index d => s v.val.1) (fun v => d v.val.1) _ (lift hs) j
  exact build (x := params x d) (H := fun v => H v.val.1) (k := fun v => k v.val.1) h (lift ht) (fun v => s v.val.1) g j (lift hk) (lift hp) j

end ProjectedCensusFV2ExactLoop

#print axioms ProjectedCensusFV2ExactLoop.build
#print axioms ProjectedCensusFV2ExactLoop.uniform
