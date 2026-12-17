module
public import Research.Combinatorics.ProjectedCensusFV2SideCircuit

@[expose] public section
namespace ProjectedCensusFV2SideRoom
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

open ProjectedCensusFV8G (Verifier acceptB Accept acceptB_spec)
open ProjectedCensusFV2UnaryMath (mul power)
variable {m t j : α → ℕ} {u : α → Word}
open ProjectedCensusFV8 (wellFormed_append run run_append run_length readWire)
open ProjectedCensusFV8C (Expr eval bounded compile size andE orE compile_length compile_eval
  compile_valid eval_congr eval_and run_preserves size_pos bounded_mono)
open ProjectedCensusFV2ForcedBits (Batch Side Fits packet stream Forced)
open ProjectedCensusFV2Short (Group Live)
open ProjectedCensusFV2Predicate (select select_spec matchExpr)
open ProjectedCensusFV2ShortenTime (program fields)
open ProjectedCensusFV2ExpressionTime (ET combine variableTime literal)
open ProjectedCensusFV2ConvolutionTime (diff)
variable {s : α → Verifier} {e : α → Expr} {G : α → Group} {n d : α → ℕ}
open ProjectedCensusFV2Envelope (bits factor log_transfer)
open ProjectedCensusFV2SideCircuit (extend guardExpr)

def base (N c : ℕ) (s : Verifier) :=
  s.n + s.gs.length + 2 + N + c + 32 + 2*factor (input^20)

def common (N c : ℕ) (s : Verifier) := (base N c s)^20

theorem logBound (L n : ℕ) (big : 32 + 2*factor (input^20) ≤ L) (le : n ≤ L^20) :
    bits n ≤ L^2 := by
  have a : bits L ≤ L+2 :=
    (Nat.log2_lt (n := L+2) (by omega)).mpr Nat.lt_two_pow_self
  have b := log_transfer (input^20) L n le
  apply b.trans
  rw [pow_two]
  exact (Nat.mul_le_mul_left _ (by omega : bits L ≤ 2*L)).trans
    (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega))

theorem wire (L : ℕ) (big : 32 + 2*factor (input^20) ≤ L) (s : Verifier)
    (small : s.n+s.gs.length ≤ L^12) : (encode s 0).length ≤ L^15 := by
  have lo : 32 ≤ L := by omega
  have p (i j : ℕ) (h : i ≤ j) := Nat.pow_le_pow_right (by omega : 0 < L) h
  have b := logBound L _ big (small.trans (p 12 20 (by decide)))
  have u : 2*bits (s.n+s.gs.length)+5 ≤ 7*L^2 := by
    have := p 0 2 (by decide)
    simp only [pow_zero] at this
    omega
  have v := Nat.mul_le_mul (show s.gs.length ≤ L^12 by omega) u
  rw [show L^12*(7*L^2) = 7*L^14 by ring] at v
  have w : 32*L^14 ≤ L^15 := by exact (Nat.mul_le_mul_right _ lo).trans_eq (pow_succ' L _).symm
  have := p 12 14 (by decide)
  have := p 2 14 (by decide)
  have := p 0 14 (by decide)
  have z := (codec s 0 []).2.2
  omega

theorem room (N c : ℕ) (s : Verifier) {t : ℕ}
    (ht : t ≤ ProjectedCensusFV2Short.bound (common N c s) c) (i : Fin t)
    (e : Bool → Expr) (h : ∀ b, bounded s.n (e b))
    (sz : ∀ b, size (e b) ≤ (base N c s)^10*(4*s.n+2)+3) :
    Fits (common N c s) i.val (fun b => extend s (e b) (h b)) := by
  unfold common at ht ⊢
  have hc : c ≤ base N c s := by unfold base; omega
  have small : s.n+s.gs.length+2 ≤ base N c s := by unfold base; omega
  have big : 32 + 2*factor (input^20) ≤ base N c s := by unfold base; omega
  generalize base N c s = L at *
  have lo : 32 ≤ L := by omega
  have p (i j : ℕ) (h : i ≤ j) := Nat.pow_le_pow_right (by omega : 0 < L) h
  have w (b : Bool) : (encode (extend s (e b) (h b)) 0).length ≤ L^15 := by
    apply wire L big
    simp only [extend,List.length_append,compile_length,guardExpr,andE,size]
    have a := (sz b).trans (Nat.add_le_add_right (Nat.mul_le_mul_left (L^10)
      (by omega : 4*s.n+2 ≤ 5*L)) 3)
    rw [show L^10*(5*L) = 5*L^11 by ring] at a
    have u : 32*L^11 ≤ L^12 := by exact (Nat.mul_le_mul_right _ lo).trans_eq (pow_succ' L _).symm
    have v := p 1 11 (by decide)
    rw [pow_one] at v
    omega
  have u : t ≤ L^3 := by
    change t ≤ bits (L^20)*c at ht
    apply ht.trans
    rw [pow_succ]
    exact Nat.mul_le_mul (logBound L _ big le_rfl) hc
  have v := p 3 15 (by decide)
  have y : 32*L^15 ≤ L^16 := by exact (Nat.mul_le_mul_right _ lo).trans_eq (pow_succ' L _).symm
  have z := p 16 20 (by decide)
  have a := w false
  have b := w true
  change Fits (L^20) _ _
  simp only [Fits,entry_length]
  omega

end ProjectedCensusFV2SideRoom

#print axioms ProjectedCensusFV2SideRoom.base
#print axioms ProjectedCensusFV2SideRoom.common
#print axioms ProjectedCensusFV2SideRoom.logBound
#print axioms ProjectedCensusFV2SideRoom.wire
#print axioms ProjectedCensusFV2SideRoom.room
