module
public import Research.Combinatorics.ProjectedCensusFV2ReplyTable

@[expose] public section
namespace ProjectedCensusFV2CachedPrune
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

theorem check (hd : NatTime x d) (hk : NatTime x k) (hp : NatTime x (fun i => 2^k i))
    (hj : NatTime x j) (l : (i : α) → List (Record (d i) (k i)))
    (hl : Poly x (fun i => serialize ((l i).map encodeRecord)))
    {w : α → Word} (hw : Poly x w) :
    BitTime x (fun i => (l i).all (passes (j i) (w i))) := by
  let P := Σ i, Record (d i) (k i)
  let a := fun r : P => word r.2.1.1
  let c := fun r : P => word r.2.1.2
  let b := fun r : P => word r.2.2
  let y := fun r : P => x r.1
  let t := fun r : P => encodeRecord r.2
  let z := fun r : P => code r.2.1
  have up {v : α → Word} (g : Poly x v) :
      Poly (fun r : P => entry (y r) ++ t r) (fun r => v r.1) :=
    thenRun (first y t) (reindex g Sigma.fst)
  apply ProjectedCensusFV2EveryTime.all l (fun _ => encodeRecord) _ hl
  have p := thenRun (second y t) (first z b)
  have r := ProjectedCensusFV2PrefixHash.time (d := fun r : P => d r.1)
    (k := fun r => k r.1) (up hd) (up hk) (up hp) (up hj)
    (fun r => r.2.1.1) (fun r => r.2.1.2) (thenRun p (first a c)) (thenRun p (second a c)) (up hw)
  exact unequal (w := fun r : P => r.2.2) r (thenRun (second y t) (second z b))

theorem step (h : Costed M B) (s : α → Verifier) (hs : Poly x (fun i => encode (s i) (d i)))
    (hd : NatTime x d) (hk : NatTime x k) (hp : NatTime x (fun i => 2^k i))
    (hj : NatTime x j) (pos : ∀ i, j i ≠ 0) (S : α → Finset Word)
    (hS : Poly x (fun i => serialize (ordered (S i)))) :
    Poly x (fun i => serialize (ordered (prune (answers (s i) (d i) (k i) (comparator M B) (j i)) (S i)))) := by
  let l := fun i => records (s i) (d i) (k i) (j i) (comparator M B)
  let t := fun i => serialize ((l i).map encodeRecord)
  let y := fun i => entry (x i) ++ t i
  have ht : Poly x t := ProjectedCensusFV2ReplyTable.build h s hs hd hk hp hj
  refine thenRun (pair (ident x) ht) ?_
  have u := first x t
  apply pruneTime (β := fun i => Bits (k i)) _ S (thenRun u hS)
  have eq (i : α) (w : Word) : keep (α := α) (β := fun i => Bits (k i)) (i := i)
      (answers (s i) (d i) (k i) (comparator M B) (j i)) w =
      (l i).all (passes (j i) w) :=
    ProjectedCensusFV2ReplyTable.agrees _ _ _ _ (pos i) _ _
  simp only [eq]
  exact check (d := fun a : α × Word => d a.1) (k := fun a => k a.1)
    (environment (thenRun u hd)) (environment (thenRun u hk)) (environment (thenRun u hp))
    (environment (thenRun u hj)) (fun a => l a.1) (environment (second x t)) (element y)

end ProjectedCensusFV2CachedPrune

#print axioms ProjectedCensusFV2CachedPrune.check
#print axioms ProjectedCensusFV2CachedPrune.step
