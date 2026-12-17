module
public import Research.Combinatorics.ProjectedCensusFV2LayerLoop

@[expose] public section
namespace ProjectedCensusFV2LayerMachine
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

open ProjectedCensusFV2LayerSpec (layers resultList)
open ProjectedCensusFV2IterationData (iterate fields context)
open ProjectedCensusFV2ArityTime (arityTime schedule)
open ProjectedCensusFV2Bridge (arity)
open ProjectedCensusFV2PaddedEval (pad recover)

theorem repartition (s : α → Verifier) (d j : α → ℕ)
    (hs : Poly x (fun i => encode (s i) (d i))) (hj : NatTime x j) :
    Poly x (fun i => encode (s i) (j i)) := by
  simp only [encode,List.append_assoc] at hs ⊢
  obtain ⟨n,h⟩ := pieces (fun i => (s i).n) _ hs
  exact concat n (concat hj (pieces d _ h).2)

theorem uniform (h : Costed M B) (A a : ℕ) (s : α → Verifier) (d : α → ℕ) :
    let src := fun i => encode (s i) (d i)
    ∃ U, Poly (pad src a U)
      (fun i => serialize (resultList (s i) (arity A a (s i)) (comparator M B) (d i))) := by
  intro src
  obtain ⟨U,p⟩ := schedule s d A a (ident src)
  have u := recover src a U
  have hd := (ProjectedCensusFV2CircuitHeader.header s d u).2.1
  have hk := arityTime s d A a u
  refine ⟨U,ProjectedCensusFV2LayerLoop.compute s (fun _ => comparator M B)
    hd hk p (fun _ => Nat.succ_pos _) ?_⟩
  have t := (params_spec (pad src a U) d).1
  have j := plus _ (fun _ => 1) t (constant _ _)
  have hs := repartition (fun v : Index d => s v.val.1) (fun v => d v.val.1) _ (lift u) j
  exact ProjectedCensusFV2ReplyTable.build h _ hs j (lift hk) (lift p) j

theorem implement (h : Costed M B) (A a : ℕ) (ha : 1 ≤ a) :
    ∃ f, Time a f ∧ ∀ (s : Verifier) d, f (encode s d) =
      serialize (resultList s (arity A a s) (comparator M B) d) := by
  obtain ⟨U,p⟩ := uniform h A a (α := Verifier × ℕ) Prod.fst Prod.snd
  obtain ⟨g,t,e⟩ := ProjectedCensusFV2Totalize.extend p
  have u := ProjectedCensusFV2PadMachine.time a U ha
  exact ⟨_,ProjectedCensusFV2PadMachine.consume u (applyTime _ t),fun s d => e (s,d)⟩

end ProjectedCensusFV2LayerMachine

#print axioms ProjectedCensusFV2LayerMachine.repartition
#print axioms ProjectedCensusFV2LayerMachine.uniform
#print axioms ProjectedCensusFV2LayerMachine.implement
