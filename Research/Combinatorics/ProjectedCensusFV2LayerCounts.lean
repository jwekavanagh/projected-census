module
public import Research.Combinatorics.ProjectedCensusFV2LayerSpec

@[expose] public section
namespace ProjectedCensusFV2LayerCounts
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
open ProjectedCensusFV2PrefixCost (pass_spec)
open ProjectedCensusFV2E (grow_card)

theorem depth (s : Verifier) (k : ℕ) (C : Comparator) (j : ℕ) :
    (layers s k C j).length ≤ 64*j^2*(2^k)^4 := by
  by_cases h : j = 0
  · simp [layers,answers,replies,h]
  let D := parameters j k
  let _ := D.field
  let _ := D.finite
  let _ := D.dec
  have u := (dimension_bounds j k).2.2
  rw [max_eq_right (by omega : 1 ≤ j)] at u
  simp only [layers,answers,replies,h,↓reduceIte,List.length_map]
  exact ProjectedCensusFV2Hash.seed_bound D.index _ u

theorem counts {Y : Type} [DecidableEq Y] (R : ℕ → List (Reply Word Y)) (n c b : ℕ)
    (len : ∀ j < n, (R (j+1)).length ≤ c)
    (cap : ∀ j < n, (decode R j).card ≤ b) :
    let z := ProjectedCensusFV2PrefixCost.run R n
    z.1 = decode R n ∧ z.2.1 ≤ n*c ∧ z.2.2 ≤ n*c*(2*b) := by
  induction n with
  | zero => simp [ProjectedCensusFV2PrefixCost.run,decode]
  | succ n ih =>
    obtain ⟨e,u,v⟩ := ih (fun j hj => len j (by omega)) (fun j hj => cap j (by omega))
    have l := len n (by omega)
    obtain ⟨eq,le⟩ := pass_spec (R (n+1)) (grow (decode R n))
    simp only [ProjectedCensusFV2PrefixCost.run,e,eq,decode,Nat.succ_mul n c,
      Nat.add_mul (n*c) c,true_and]
    exact ⟨Nat.add_le_add u l,Nat.add_le_add v (le.trans (Nat.mul_le_mul l
      ((grow_card _).trans (Nat.mul_le_mul_left 2 (cap n (by omega))))))⟩

theorem total (s : Verifier) (k : ℕ) (C : Comparator) (hk : 1 ≤ k) (d : ℕ) :
    let z := ProjectedCensusFV2PrefixCost.run (layers s k C) d
    ordered z.1 = resultList s k C d ∧ z.2.1 ≤ 64*d^3*(2^k)^4 ∧ z.2.2 ≤ 256*d^3*(2^k)^6 := by
  have h := counts (layers s k C) d (64*d^2*(2^k)^4) (2*(2^k)^2)
    (fun j hj => (depth s k C _).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hj 2))))
    (fun j _ => by
      have h := card s k C hk j
      rw [resultList,ordered,Finset.length_sort] at h
      exact h.le)
  exact ⟨congrArg ordered h.1,h.2.1.trans_eq (by ring),h.2.2.trans_eq (by ring)⟩

end ProjectedCensusFV2LayerCounts

#print axioms ProjectedCensusFV2LayerCounts.depth
#print axioms ProjectedCensusFV2LayerCounts.counts
#print axioms ProjectedCensusFV2LayerCounts.total
