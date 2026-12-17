module
public import Research.Combinatorics.ProjectedCensusFV2DecodeTime

@[expose] public section
namespace ProjectedCensusFV2ThresholdMachine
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

open ProjectedCensusFV2Envelope (bits)
open ProjectedCensusFV2Bridge (arity decoder)
open ProjectedCensusFV2WireAPI (readReply)
open ProjectedCensusFV2Envelope (reply_roundtrip)
open ProjectedCensusFV2ArityTime (schedule arityTime)
open ProjectedCensusFV2PaddedEval (pad recover)
open ProjectedCensusFV2Flip (HasComparator)

theorem run (h : Costed M B) (A a : ℕ) (s : α → Verifier) (d : α → ℕ) :
    let src := fun i => encode (s i) (d i)
    let E := decoder (arity A a) (fun _ => answer (comparator M B))
    ∃ U, Poly (pad src a U) (fun i => serialize (E (s i) (d i))) := by
  intro src E
  obtain ⟨U,p⟩ := schedule s d A a (ident src)
  have u := recover src a U
  have hd := (ProjectedCensusFV2CircuitHeader.header s d u).2.1
  have hk := arityTime s d A a u
  exact ⟨U,ProjectedCensusFV2DecodeTime.compute h s u hd hk p (fun i => Nat.succ_pos _)⟩

theorem implement (h : Costed M B) (A a : ℕ) (ha : 1 ≤ a) :
    ∃ f, Time a f ∧ ∀ (s : Verifier) d, f (encode s d) =
      serialize (decoder (arity A a) (fun _ => answer (comparator M B)) s d) := by
  obtain ⟨U,p⟩ := run h A a (α := Verifier × ℕ) Prod.fst Prod.snd
  obtain ⟨g,t,e⟩ := ProjectedCensusFV2Totalize.extend p
  have u := ProjectedCensusFV2PadMachine.time a U ha
  exact ⟨_,ProjectedCensusFV2PadMachine.consume u (applyTime _ t),fun s d => e (s,d)⟩

theorem transfer (g : ℕ → ℕ) (A a : ℕ) (ha : 1 ≤ a)
    (growth : ∀ n, g n ≤ A*bits n^a) (h : HasComparator g) :
    ∃ q k V, ∃ T : Table q k, Enumerates T a V ∧
      ∀ w, Halted T (ProjectedCensusFV2Envelope.clock a V w.length) w := by
  obtain ⟨q,k,B,M,cost,correct⟩ := h
  obtain ⟨f,⟨V,u,v,T,t⟩,e⟩ := implement cost A a ha
  have cover := (ProjectedCensusFV2Bridge.threshold (comparator M B) g A a growth correct).1
  refine ⟨u,v,V,T,⟨fun s d _ => (t _).1,?_⟩,fun w => (t w).1⟩
  intro s d hd z hz unique
  have eq : algorithm T a V (encode s d) = f (encode s d) := (t _).2
  rw [eq,e]
  simpa only [readReply,reply_roundtrip _ _ (reply_count _),Option.getD_some] using
    cover s d hd z hz unique

end ProjectedCensusFV2ThresholdMachine

#print axioms ProjectedCensusFV2ThresholdMachine.run
#print axioms ProjectedCensusFV2ThresholdMachine.implement
#print axioms ProjectedCensusFV2ThresholdMachine.transfer
