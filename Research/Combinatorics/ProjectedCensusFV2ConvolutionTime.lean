module
public import Research.Combinatorics.ProjectedCensusFV2FieldSum

public import Mathlib.Algebra.BigOperators.NatAntidiagonal
@[expose] public section
namespace ProjectedCensusFV2ConvolutionTime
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
open ProjectedCensusFV2Shift (mul unit)

open ProjectedCensusFV2Search (convolution)
open ProjectedCensusFV2FieldSum (reduceBits)

theorem coeff {m : ℕ} (a c : Bits m) (n : ℕ) :
    convolution a c n = ∑ j : Fin (n+1),
      ProjectedCensusFV2Search.get a j.val * ProjectedCensusFV2Search.get c (n-j.val) := by
  rw [convolution,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range]

theorem diff {m n : α → ℕ} (hm : NatTime x m) (hn : NatTime x n) :
    NatTime x (fun i => m i - n i) :=
  concat (ProjectedCensusFV2UnaryEq.diff m n hm hn) (constant _ [false])

theorem times {m : α → ℕ} (hv : FieldTime x v) (hw : FieldTime x w) (hm : NatTime x m) :
    BitTime x (fun i => bit (convolution (v i) (w i) (m i))) := by
  let n := fun i => m i+1
  have hn : NatTime x n := plus m (fun _ => 1) hm (constant _ _)
  have j := (params_spec x n).1
  have a := atIndex _ (v := fun a : Index n => v a.val.1) (lift hv) j
  have c := atIndex _ (v := fun a : Index n => w a.val.1) (lift hw)
    (diff (lift (n := n) hm) j)
  have andBit : ∀ u v : ZMod 2, bit (u*v) = (bit u && bit v) := by decide
  simp only [coeff]
  apply reduceBits _ hn
  simp only [andBit]
  exact logic (fun u v => u && v) _ _ a c

theorem matchBit {m : α → ℕ} (hz : FieldTime x z) (hv : FieldTime x v)
    (hw : FieldTime x w) (hm : NatTime x m) :
    BitTime x (fun i => decide (((if m i = b i then 1 else 0) : ZMod 2) +
      ProjectedCensusFV2Search.get (z i) (m i) = convolution (v i) (w i) (m i))) := by
  have e : ∀ a c : ZMod 2, decide (a = c) = (bit a == bit c) := by decide
  have g (i : α) : bit (if m i = b i then 1 else 0) = decide (m i = b i) := by
    by_cases h : m i = b i <;> simp [h, bit]
  simp only [e,bit_sum,g]
  exact logic (fun a c => a == c) _ _
    (logic (fun a c => a != c) _ _ (ProjectedCensusFV2UnaryEq.equal _ _ hm (width hz))
      (atIndex _ hz hm)) (times hv hw hm)

end ProjectedCensusFV2ConvolutionTime

#print axioms ProjectedCensusFV2ConvolutionTime.coeff
#print axioms ProjectedCensusFV2ConvolutionTime.diff
#print axioms ProjectedCensusFV2ConvolutionTime.times
#print axioms ProjectedCensusFV2ConvolutionTime.matchBit
