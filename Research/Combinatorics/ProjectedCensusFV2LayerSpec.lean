module
public import Research.Combinatorics.ProjectedCensusFV2ThresholdMachine

@[expose] public section
namespace ProjectedCensusFV2LayerSpec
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

def layers (s : Verifier) (k : ℕ) (C : Comparator) (j : ℕ) := answers s j k C j
def resultList (s : Verifier) (k : ℕ) (C : Comparator) (d : ℕ) :=
  ordered (decode (layers s k C) d)

theorem card (s : Verifier) (k : ℕ) (C : Comparator) (hk : 1 ≤ k) (d : ℕ) :
    (resultList s k C d).length < 2*(2^k)^2 := by
  rw [resultList,ordered,Finset.length_sort]
  cases d with
  | zero =>
    rw [decode,Finset.card_singleton]
    have : 0 < (2^k : ℕ)^2 := by positivity
    omega
  | succ j =>
    let D := parameters (j+1) k
    let _ := D.field
    let _ := D.finite
    let _ := D.dec
    let p := coordinateProjection D.coords (dimension_bounds (j+1) k).1
    rw [← coordinate_card k]
    apply ProjectedCensusFV2E.decode_card_width
    intro T hw large
    have size : 4*(j+1)*(Fintype.card (Bits k))^2 ≤ Fintype.card D.F := by
      rw [← Fintype.card_congr D.index,Fintype.card_fin,coordinate_card]
      exact (dimension_bounds (j+1) k).2.1
    have ge : 2 ≤ Fintype.card (Bits k) := by
      rw [coordinate_card]
      exact Nat.le_self_pow (by omega) 2
    obtain ⟨i,h⟩ := spread p (coordinateProjection_surjective _ _) size ge T _ (faithful T hw) large
    simp only [layers,answers,replies,Nat.succ_ne_zero,↓reduceIte]
    exact ⟨_,List.mem_map.mpr ⟨i,all_seeds D.index i,rfl⟩,h⟩

theorem included (s : Verifier) (k : ℕ) (C : Comparator) (hk : 1 ≤ k)
    (hc : Excludes readBit k (envelope s) (coordinates k (answer C)))
    (d : ℕ) (hd : d ≤ s.n) (z : Word) (hf : feasible s d z)
    (hu : ∀ x, feasible s d x → x = z) : z ∈ resultList s k C d := by
  obtain ⟨w,hw,rfl⟩ := hf
  rw [resultList,ordered,Finset.mem_sort]
  apply ProjectedCensusFV2E.decode_contains_prefix _ w d (by rw [hw.1]; exact hd)
  intro j hj r hr
  have jd := hj
  have unique (x : Word) (h : feasible s j x) : x = w.take j := by
    obtain ⟨v,hv,rfl⟩ := h
    have e := congrArg (List.take j) (hu _ ⟨v,hv,rfl⟩)
    simpa only [List.take_take,Nat.min_eq_left jd] using e
  have h := (candidates_spec s j k (jd.trans hd) hk (parameters j k)
    (coordinates k (answer C)) hc).2.2 _ ⟨w,hw,rfl⟩ unique
  rw [← ProjectedCensusFV2DecodeSize.finalList,ProjectedCensusFV2DecodeSize.live,
    ordered,Finset.mem_sort] at h
  cases j with
  | zero => simp [layers,answers,replies] at hr
  | succ j =>
    rw [decode,mem_prune] at h
    exact h.2 r hr

end ProjectedCensusFV2LayerSpec

#print axioms ProjectedCensusFV2LayerSpec.layers
#print axioms ProjectedCensusFV2LayerSpec.resultList
#print axioms ProjectedCensusFV2LayerSpec.card
#print axioms ProjectedCensusFV2LayerSpec.included
