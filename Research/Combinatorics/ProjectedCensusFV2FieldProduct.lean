module
public import Research.Combinatorics.ProjectedCensusFV2FieldStep

@[expose] public section
namespace ProjectedCensusFV2FieldProduct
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

open ProjectedCensusFV2Shift (shift multiply mul cache_eq)

theorem expansion {m : ℕ} (z : Bits m) (n : ℕ) (v : Bits m) (w : Bits n) :
    multiply z n v w =
      ∑ j : Fin n, if w j = 0 then 0 else (shift z)^[j.val] v := by
  induction n generalizing v with
  | zero => simp [multiply]
  | succ n ih =>
    rw [multiply,cache_eq,Fin.sum_univ_succ,ih]
    rfl

theorem mask {t : α → ZMod 2} (ht : BitTime x (fun i => bit (t i))) (hv : FieldTime x v) :
    FieldTime x (fun i => if t i = 0 then 0 else v i) := by
  have u := conditional ht hv (zero (width hv))
  have e (i : α) : word (if t i = 0 then 0 else v i) =
      if bit (t i) then word (v i) else word (0 : Bits (b i)) := by
    by_cases h : t i = 0 <;> simp [bit,h]
  simp only [FieldTime,e]
  exact u

theorem product (hz : FieldTime x z) (hv : FieldTime x v) (hw : FieldTime x w) :
    FieldTime x (fun i => mul (z i) (v i) (w i)) := by
  simp only [mul,expansion]
  apply ProjectedCensusFV2FieldSum.sum _ (width hz) (width hz)
  refine mask (t := fun a : Index b => w a.val.1 ⟨a.val.2,a.property⟩) (coordinate hw) ?_
  exact ProjectedCensusFV2FieldStep.shifts (z := fun a : Index b => z a.val.1)
    (v := fun a => v a.val.1) (lift hz) (lift hv) (params_spec x b).1

theorem oneTime (hb : NatTime x b) :
    FieldTime x (fun i => ProjectedCensusFV2Shift.unit (b i)) := by
  apply tab _ _ hb
  have e (m : ℕ) (j : Fin m) :
      bit (ProjectedCensusFV2Shift.unit m j) = decide (j.val = 0) := by
    unfold ProjectedCensusFV2Shift.unit
    split <;> simp_all [bit]
  simp only [e]
  exact ProjectedCensusFV2UnaryEq.equal _ (fun _ => 0) (params_spec x b).1 (constant _ _)

theorem powers {n : α → ℕ} (hz : FieldTime x z) (hv : FieldTime x v) (hn : NatTime x n) :
    FieldTime x (fun i => (mul (z i) (v i))^[n i] (ProjectedCensusFV2Shift.unit (b i))) := by
  apply ProjectedCensusFV2FieldStep.orbit (fun i => mul (z i) (v i)) (oneTime (width hz)) hn
  intro β p y w h g
  exact product (z := fun i => z (p i)) (v := fun i => v (p i))
    (thenRun h (reindex hz p)) (thenRun h (reindex hv p)) g

end ProjectedCensusFV2FieldProduct

#print axioms ProjectedCensusFV2FieldProduct.expansion
#print axioms ProjectedCensusFV2FieldProduct.mask
#print axioms ProjectedCensusFV2FieldProduct.product
#print axioms ProjectedCensusFV2FieldProduct.oneTime
#print axioms ProjectedCensusFV2FieldProduct.powers
