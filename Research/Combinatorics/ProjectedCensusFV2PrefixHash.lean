module
public import Research.Combinatorics.ProjectedCensusFV2PruneTime

@[expose] public section
namespace ProjectedCensusFV2PrefixHash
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

def partialHash (d k m : ℕ) (a c : Bits (dimension d k)) (u : Fin m → Bool) : Bits k :=
  let z := select (dimension d k)
  truncate (dimension_bounds d k).1 (mul z c (eval z a u))

theorem equal (d k m : ℕ) (a c : Bits (dimension d k)) (u : Fin m → Bool) :
    let D := parameters d k
    letI := D.field
    hashMap (coordinateProjection D.coords (dimension_bounds d k).1) (a,c)
      (fun j => if u j then 1 else 0) = partialHash d k m a c u := by
  let D := parameters d k
  let _ := D.field
  let A : D.F := a
  let C : D.F := c
  let z := select (dimension d k)
  have p (n : ℕ) : A^n = (mul z a)^[n] (unit (dimension d k)) := by
    induction n with
    | zero => rw [pow_zero]; rfl
    | succ n ih =>
      rw [pow_succ',ih,Function.iterate_succ_apply']
      rfl
  have e (j : Fin m) : (if u j then (1 : D.F) else 0) * A^j.val =
      if u j then (mul z a)^[j.val] (unit (dimension d k)) else (0 : Bits (dimension d k)) := by
    cases h : u j
    · rw [ite_eq_right (by decide),zero_mul,ite_eq_right (by decide)]; rfl
    · exact (one_mul (A^j.val)).trans (p _)
  change coordinateProjection D.coords (dimension_bounds d k).1 (C * ∑ j : Fin m,
    (if u j then (1 : D.F) else 0) * A^j.val) = _
  simp only [e]
  rfl

def bitsAt (j : ℕ) (w : Word) (i : Fin j) := w[i.val]?.getD false

theorem time (hd : NatTime x d) (hk : NatTime x k) (hp : NatTime x (fun i => 2^k i))
    (hj : NatTime x j) (a c : (i : α) → Bits (dimension (d i) (k i)))
    (ha : FieldTime x a) (hc : FieldTime x c) {w : α → Word} (hw : Poly x w) :
    FieldTime (b := k) x (fun i => partialHash (d i) (k i) (j i) (a i) (c i) (bitsAt (j i) (w i))) := by
  obtain ⟨hm,hn⟩ := ProjectedCensusFV2SeedTime.dims hd hk hp
  have u := tab j (fun i => bitsAt (j i) (w i)) hj (read (lift hw) (params_spec x j).1)
  exact ProjectedCensusFV2HashValue.hashTime (fun i => bitsAt (j i) (w i))
    (fun i => (dimension_bounds (d i) (k i)).1)
    (ProjectedCensusFV2ModulusTime.selectTime hm hn) ha hc u hk

def response (C : Comparator) (s : Verifier) (d k j : ℕ) (a c : Bits (dimension d k)) :=
  coordinates k (answer C) (tuple s d k j a c)

theorem test (h : Costed M B) (s : α → Verifier) (hs : Poly x (fun i => encode (s i) (d i)))
    (hd : NatTime x d) (hk : NatTime x k) (hp : NatTime x (fun i => 2^k i))
    (hj : NatTime x j) (a c : (i : α) → Bits (dimension (d i) (k i)))
    (ha : FieldTime x a) (hc : FieldTime x c) {w : α → Word} (hw : Poly x w) :
    BitTime x (fun i => decide (partialHash (d i) (k i) (j i) (a i) (c i) (bitsAt (j i) (w i)) ≠
      response (comparator M B) (s i) (d i) (k i) (j i) (a i) (c i))) := by
  have u := ProjectedCensusFV2TupleQueries.build s hs hd hk hp hj a c ha hc
  have v := ProjectedCensusFV2CompareTime.response h _ k
    (by intro i; simp [tuple,ProjectedCensusFV2Masks.queries]) u
  exact ProjectedCensusFV2PruneTime.unequal (time hd hk hp hj a c ha hc hw) v

end ProjectedCensusFV2PrefixHash

#print axioms ProjectedCensusFV2PrefixHash.partialHash
#print axioms ProjectedCensusFV2PrefixHash.equal
#print axioms ProjectedCensusFV2PrefixHash.bitsAt
#print axioms ProjectedCensusFV2PrefixHash.time
#print axioms ProjectedCensusFV2PrefixHash.response
#print axioms ProjectedCensusFV2PrefixHash.test
