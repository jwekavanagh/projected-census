module
public import Research.Combinatorics.ProjectedCensusFV2PaddedEval

@[expose] public section
namespace ProjectedCensusFV2ArityTime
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
open ProjectedCensusFV2Exact (digit bit bit_sum)
open ProjectedCensusFV2Search (Bits)
variable {b : α → ℕ} {v w z : (i : α) → Bits (b i)}
open ProjectedCensusFV2FieldWire



open ProjectedCensusFV2EveryTime (inputs)
open ProjectedCensusFV2EncodedLoop (expand transform)
open ProjectedCensusFV2Exact (dimension)
open ProjectedCensusFV2Explicit (order parameters family)
open ProjectedCensusFV2Search (vectors vectors_length)
open ProjectedCensusFV2ModulusTime (Points outer inner)
open ProjectedCensusFV2Hash (seeds)
open ProjectedCensusFV2HashSpec (applySeed family_eq)
open ProjectedCensusFV2CubeTime (build)

open ProjectedCensusFV2PadMachine (stage rounds padded)
open ProjectedCensusFV2Envelope (bits clock exponent clock_transfer)
open ProjectedCensusFV2SeedTime (double)


open ProjectedCensusFV8G (Verifier)
open ProjectedCensusFV2Masks (envelope)
open ProjectedCensusFV2Bridge (arity)
open ProjectedCensusFV2PaddedEval (pad sufficient recover)
open ProjectedCensusFV2UnaryMath (mul power)

theorem envelopeTime (s : α → Verifier) (d : α → ℕ)
    (h : Poly x (fun i => encode (s i) (d i))) : NatTime x (fun i => envelope (s i)) := by
  obtain ⟨hn,_,hg,_⟩ := ProjectedCensusFV2CircuitHeader.header s d h
  have c (n : ℕ) : NatTime x (fun _ => n) := constant _ _
  have u := mul _ _ (c 2) hn
  have N := plus _ _ (plus _ _ (plus _ _ hn hg) u) (c 3)
  have L := plus _ _ N (c 2)
  have F := plus _ _ (plus _ _ (plus _ _ (mul _ _ (c 4) hg) (c 1))
    (mul _ _ (c 4) (plus _ _ u (c 3)))) (c 1)
  exact plus _ _ L (mul _ _ F (plus _ _ (c 5) (mul _ _ (c 3) L)))

theorem arityTime (s : α → Verifier) (d : α → ℕ) (A a : ℕ)
    (h : Poly x (fun i => encode (s i) (d i))) : NatTime x (fun i => arity A a (s i)) := by
  have l := thenRun (envelopeTime s d h) (ProjectedCensusFV2WidthScan.width _)
  exact plus _ _ (mul (fun _ => A) _ (constant _ _) (power _ l a))
    (show NatTime x (fun _ => 1) from constant _ _)

theorem arityBound (s : α → Verifier) (d : α → ℕ) (A a : ℕ)
    (h : Poly x (fun i => encode (s i) (d i))) :
    ∃ B, ∀ i, arity A a (s i) ≤ B * bits (x i).length ^ a := by
  obtain ⟨p,q,k,M,hm⟩ := envelopeTime s d h
  refine ⟨exponent a A p + 1,fun i => ?_⟩
  have lt := ProjectedCensusFV2Composition.length M (p.val (x i).length) (x i)
  rw [(hm i).2] at lt
  have le : envelope (s i) ≤ p.val (x i).length := by simp [encodeNat] at lt; omega
  have l := ProjectedCensusFV2Envelope.log_transfer p _ _ le
  have pos : 0 < bits (x i).length ^ a := Nat.pow_pos (by unfold bits; omega)
  rw [arity,Nat.succ_mul,exponent,Nat.mul_assoc,← Nat.mul_pow]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left l _)) pos

theorem schedule (s : α → Verifier) (d : α → ℕ) (A a : ℕ)
    (h : Poly x (fun i => encode (s i) (d i))) :
    ∃ B, NatTime (pad x a B) (fun i => 2^arity A a (s i)) := by
  obtain ⟨B,hB⟩ := arityBound s d A a h
  exact ⟨B,sufficient (thenRun (recover _ _ _) (arityTime s d A a h)) hB⟩

end ProjectedCensusFV2ArityTime

#print axioms ProjectedCensusFV2ArityTime.envelopeTime
#print axioms ProjectedCensusFV2ArityTime.arityTime
#print axioms ProjectedCensusFV2ArityTime.arityBound
#print axioms ProjectedCensusFV2ArityTime.schedule
