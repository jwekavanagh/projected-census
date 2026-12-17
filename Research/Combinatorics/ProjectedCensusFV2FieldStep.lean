module
public import Research.Combinatorics.ProjectedCensusFV2FieldSum

@[expose] public section
namespace ProjectedCensusFV2FieldStep
open ProjectedCensusFV2Triple ProjectedCensusFV2WireCodec ProjectedCensusFV2Time
open ProjectedCensusFV2Transducer
open ProjectedCensusFV2Envelope (Bound num input entry)
open ProjectedCensusFV2PolyLoop
open ProjectedCensusFV8C (encodeNat)
open ProjectedCensusFV8F (msbValue)
open ProjectedCensusFV2Stream (scan)
open ProjectedCensusFV2PairPoly
open ProjectedCensusFV8G (word word_length word_value)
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

open ProjectedCensusFV2Shift (shift cache_eq)
open ProjectedCensusFV2IterationData (context fields iterate)

theorem lastBit (h : FieldTime x v) :
    BitTime x (fun i => bit (ProjectedCensusFV2Search.get (v i) (b i-1))) := by
  have u := ProjectedCensusFV2UnaryEq.diff b (fun _ => 1) (width h) (constant _ (encodeNat 1))
  exact atIndex (fun i => b i-1) h (concat u (constant _ [false]))

theorem shift_eq {m : ℕ} (z v : Bits m) (j : Fin m) :
    bit (shift z v j) =
      (((false :: word v)[j.val]?.getD false) !=
        (bit (ProjectedCensusFV2Search.get v (m-1)) && bit (z j))) := by
  have e : ∀ a b c : ZMod 2, bit (a - b*c) = (bit a != (bit b && bit c)) := by decide
  rw [shift,cache_eq,e]
  cases h : j.val with
  | zero => simp [bit]
  | succ n => simp [get]

theorem shiftTime (hz : FieldTime x z) (hv : FieldTime x v) :
    FieldTime x (fun i => shift (z i) (v i)) := by
  apply tab _ _ (width hz)
  simp only [shift_eq]
  have u := read (lift (n := b) (concat (constant x [false]) hv)) (params_spec x b).1
  exact logic (fun a c => a != c) _ _ u
    (logic (fun a c => a && c) _ _ (lift (lastBit hv)) (coordinate hz))

theorem orbit {n : α → ℕ} (f : (i : α) → Bits (b i) → Bits (b i))
    (hv : FieldTime x v) (hn : NatTime x n)
    (step : ∀ (β : Type) (p : β → α) (y : β → Word) (w : (i : β) → Bits (b (p i))),
      Poly y (fun i => x (p i)) → FieldTime y w → FieldTime y (fun i => f (p i) (w i))) :
    FieldTime x (fun i => (f i)^[n i] (v i)) := by
  let s := fun i j => word ((f i)^[j] (v i))
  refine iterate n s (fun i => word (v i)) hn hv hv (by intros; simp [s,length]) ?_
  simp only [s,Function.iterate_succ_apply']
  exact step (Index n) (fun a => a.val.1) (ProjectedCensusFV2IterationData.inputAt x n s)
    (fun a => (f a.val.1)^[a.val.2] (v a.val.1)) (context (ident x)) (fields x n s).2

theorem shifts {n : α → ℕ} (hz : FieldTime x z) (hv : FieldTime x v) (hn : NatTime x n) :
    FieldTime x (fun i => (shift (z i))^[n i] (v i)) := by
  apply orbit (fun i => shift (z i)) hv hn
  intro β p y w h g
  exact shiftTime (z := fun i => z (p i)) (thenRun h (reindex hz p)) g

end ProjectedCensusFV2FieldStep

#print axioms ProjectedCensusFV2FieldStep.lastBit
#print axioms ProjectedCensusFV2FieldStep.shift_eq
#print axioms ProjectedCensusFV2FieldStep.shiftTime
#print axioms ProjectedCensusFV2FieldStep.orbit
#print axioms ProjectedCensusFV2FieldStep.shifts
