module
public import Research.Combinatorics.ProjectedCensusFV2ExactLoop

@[expose] public section
namespace ProjectedCensusFV2ExactMachine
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
open ProjectedCensusFV2ArityTime (envelopeTime)
open ProjectedCensusFV2PaddedEval (recover sufficient)
open ProjectedCensusFV2Envelope (exponent log_transfer)

def ArityTime (K : ℕ → ℕ) := NatTime encodeNat K

theorem commonTime (L : ℕ) (s : α → Verifier) (d : α → ℕ)
    (hs : Poly x (fun i => encode (s i) (d i))) :
    NatTime x (fun i => common L (s i)) := by
  have c (n : ℕ) : NatTime x (fun _ => n) := constant _ _
  exact plus _ _ (plus _ _ (c L) (mul _ _ (c 4) (envelopeTime s d hs))) (c 6)

theorem uniform (h : Costed M B) (K : ℕ → ℕ) (A a L : ℕ) (t : ArityTime K)
    (growth : ∀ H ≥ L, 1 ≤ K H ∧ K H ≤ A*bits H^a)
    (s : α → Verifier) (d : α → ℕ) :
    let src := fun i => encode (s i) (d i)
    let m := fun i => common L (s i)
    ∃ U, Poly (ProjectedCensusFV2PaddedEval.pad src a U)
      (fun i => serialize (resultList (s i) (K (m i)) (tagged (comparator M B) (m i)) (d i))) := by
  intro src m
  have ht : NatTime src m := commonTime L s d (ident src)
  have hk : NatTime src (fun i => K (m i)) := thenRun ht (reindex t m)
  have big (i : α) : L ≤ m i := by unfold m common; omega
  obtain ⟨p,Q,R,T,u⟩ := ht
  let U := exponent a A p
  have hu (i : α) : K (m i) ≤ U * bits (src i).length ^ a := by
    have le := ProjectedCensusFV2Composition.length T (p.val (src i).length) (src i)
    rw [(u i).2] at le
    have lm : m i ≤ p.val (src i).length := by simp [encodeNat] at le; omega
    apply (growth _ (big i)).2.trans
    unfold U exponent
    rw [Nat.mul_assoc,← Nat.mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (log_transfer p _ _ lm) _)
  have v := recover src a U
  have hd := (ProjectedCensusFV2CircuitHeader.header s d v).2.1
  have hp := sufficient (thenRun v hk) hu
  exact ⟨U,ProjectedCensusFV2ExactLoop.uniform h s v hd
    (thenRun v (commonTime L s d (ident src))) (thenRun v hk) hp (fun i => (growth _ (big i)).1)⟩

theorem implement (h : Costed M B) (K : ℕ → ℕ) (A a L : ℕ) (ha : 1 ≤ a) (t : ArityTime K)
    (growth : ∀ H ≥ L, 1 ≤ K H ∧ K H ≤ A*bits H^a) :
    ∃ f, Time a f ∧ ∀ (s : Verifier) d, f (encode s d) =
      serialize (resultList s (K (common L s)) (tagged (comparator M B) (common L s)) d) := by
  obtain ⟨U,p⟩ := uniform h K A a L t growth (α := Verifier × ℕ) Prod.fst Prod.snd
  obtain ⟨g,u,e⟩ := ProjectedCensusFV2Totalize.extend p
  have v := ProjectedCensusFV2PadMachine.time a U ha
  exact ⟨_,ProjectedCensusFV2PadMachine.consume v (applyTime _ u),fun s d => e (s,d)⟩

end ProjectedCensusFV2ExactMachine

#print axioms ProjectedCensusFV2ExactMachine.ArityTime
#print axioms ProjectedCensusFV2ExactMachine.commonTime
#print axioms ProjectedCensusFV2ExactMachine.uniform
#print axioms ProjectedCensusFV2ExactMachine.implement
