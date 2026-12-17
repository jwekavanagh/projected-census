module
public import Research.Combinatorics.ProjectedCensusFV2CachedPrune

@[expose] public section
namespace ProjectedCensusFV2DecodeSize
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
open ProjectedCensusFV2Exact (candidates)

def live (s : Verifier) (d k : ℕ) (C : Comparator) (j : ℕ) :=
  ordered (decode (answers s d k C) j)

theorem finalList (s : Verifier) (d k : ℕ) (C : Comparator) :
    live s d k C d = candidates s d k (parameters d k) (coordinates k (answer C)) := rfl

theorem card (s : Verifier) (d k : ℕ) (C : Comparator) (hk : 1 ≤ k) (j : ℕ) (hj : j ≤ d) :
    (live s d k C j).length < 2*(2^k)^2 := by
  let D := parameters d k
  let _ := D.field
  let _ := D.finite
  let _ := D.dec
  rw [live,ordered,Finset.length_sort]
  cases j with
  | zero =>
    rw [decode,Finset.card_singleton]
    have p : 0 < (2^k : ℕ)^2 := by positivity
    omega
  | succ i =>
    rw [← coordinate_card k]
    apply ProjectedCensusFV2Hash.survivor_bound D.index
      (coordinateProjection D.coords (dimension_bounds d k).1)
      (coordinateProjection_surjective _ _) (fun j p => response C s d k j p.1 p.2)
    · rw [coordinate_card]
      exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hj)).trans (dimension_bounds d k).2.1
    · rw [coordinate_card]
      exact Nat.le_self_pow (by omega) 2

theorem storage (l : List Word) (m : ℕ) (h : ∀ w ∈ l, List.length w ≤ m) :
    (serialize l).length ≤ l.length * (2*m+2) + 1 := by
  induction l with
  | nil => simp [serialize]
  | cons w l ih =>
    have hw := h w (by simp)
    have ht := ih (fun v hv => h v (by simp [hv]))
    rw [serialize,List.length_cons,List.length_append,entry_length,List.length_cons,Nat.succ_mul l.length]
    omega

theorem limit (s : Verifier) (d k : ℕ) (C : Comparator) (hk : 1 ≤ k) (j : ℕ) (hj : j ≤ d) :
    (serialize (live s d k C j)).length ≤ (encodeNat (2*(2^k)^2*(2*d+2))).length := by
  apply (storage _ d ?_).trans
  · simp only [encodeNat,List.length_append,List.length_replicate,List.length_singleton]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (card s d k C hk j hj).le) _
  · intro w hw
    simp only [live,ordered,Finset.mem_sort] at hw
    exact (decode_width _ _ _ hw).le.trans hj

end ProjectedCensusFV2DecodeSize

#print axioms ProjectedCensusFV2DecodeSize.live
#print axioms ProjectedCensusFV2DecodeSize.finalList
#print axioms ProjectedCensusFV2DecodeSize.card
#print axioms ProjectedCensusFV2DecodeSize.storage
#print axioms ProjectedCensusFV2DecodeSize.limit
