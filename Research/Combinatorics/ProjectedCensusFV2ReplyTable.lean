module
public import Research.Combinatorics.ProjectedCensusFV2PrefixHash

@[expose] public section
namespace ProjectedCensusFV2ReplyTable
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

abbrev Seed (d k : ℕ) := Bits (dimension d k) × Bits (dimension d k)
abbrev Record (d k : ℕ) := Seed d k × Bits k

def encodeRecord {d k : ℕ} (p : Record d k) := entry (code p.1) ++ word p.2

def records (s : Verifier) (d k j : ℕ) (C : Comparator) : List (Record d k) :=
  (pairs (dimension d k)).map fun p => (p,response C s d k j p.1 p.2)

def answers (s : Verifier) (d k : ℕ) (C : Comparator) :=
  let D := parameters d k
  letI := D.field
  replies D.index (coordinateProjection D.coords (dimension_bounds d k).1)
    (fun j p => response C s d k j p.1 p.2)

def passes {d k : ℕ} (j : ℕ) (w : Word) (p : Record d k) :=
  decide (partialHash d k j p.1.1 p.1.2 (bitsAt j w) ≠ p.2)

theorem agrees (s : Verifier) (d k j : ℕ) (hj : j ≠ 0) (C : Comparator) (w : Word) :
    keep (α := Unit) (β := fun _ => Bits k) (i := ()) (answers s d k C j) w =
      (records s d k j C).all (passes j w) := by
  have e : seeds (parameters d k).index = pairs (dimension d k) := by
    change seeds (ProjectedCensusFV2Explicit.order (dimension d k)) = _
    unfold seeds pairs
    rw [ProjectedCensusFV2SeedList.order_eq]
  simp only [answers,keep,replies,hj,ite_false,e,records,List.all_map,Function.comp_def,passes]
  erw [List.all_map]
  simp only [Function.comp_def]
  congr 1
  funext p
  have he := ProjectedCensusFV2PrefixHash.equal d k j p.1 p.2 (bitsAt j w)
  exact congrArg (fun z : Bits k => decide (z ≠ response C s d k j p.1 p.2)) he

theorem build (h : Costed M B) (s : α → Verifier) (hs : Poly x (fun i => encode (s i) (d i)))
    (hd : NatTime x d) (hk : NatTime x k) (hp : NatTime x (fun i => 2^k i))
    (hj : NatTime x j) :
    Poly x (fun i => serialize ((records (s i) (d i) (k i) (j i) (comparator M B)).map encodeRecord)) := by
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
  have v := ProjectedCensusFV2CompareTime.response h _ (fun r : P => k r.1)
    (by intro i; simp [tuple,ProjectedCensusFV2Masks.queries]) u
  exact pair (second y t) v

end ProjectedCensusFV2ReplyTable

#print axioms ProjectedCensusFV2ReplyTable.encodeRecord
#print axioms ProjectedCensusFV2ReplyTable.records
#print axioms ProjectedCensusFV2ReplyTable.answers
#print axioms ProjectedCensusFV2ReplyTable.passes
#print axioms ProjectedCensusFV2ReplyTable.agrees
#print axioms ProjectedCensusFV2ReplyTable.build
