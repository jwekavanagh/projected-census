module
public import Research.Combinatorics.ProjectedCensusFV2FieldWire

@[expose] public section
namespace ProjectedCensusFV2FieldSum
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

def parity := scan (fun (p a : Bool) => (p != a,none)) (fun p => some p)

theorem parity_eq (m : ℕ) (f : Fin m → ZMod 2) (p : Bool) :
    parity p (List.ofFn (fun j => bit (f j))) = [p != bit (∑ j, f j)] := by
  induction m generalizing p with
  | zero => simp [parity,scan,bit]
  | succ m ih =>
    rw [List.ofFn_succ,Fin.sum_univ_succ,bit_sum]
    have assoc : ∀ a b c : Bool, ((a != b) != c) = (a != (b != c)) := by decide
    rw [← assoc]
    exact ih (fun i => f i.succ) _

theorem reduceBits {n : α → ℕ} (f : (i : α) → Fin (n i) → ZMod 2)
    (hn : NatTime x n)
    (h : BitTime (params x n) (fun a => bit (f a.val.1 ⟨a.val.2,a.property⟩))) :
    BitTime x (fun i => bit (∑ j, f i j)) := by
  have u := tab n (fun i j => bit (f i j)) hn h
  have t : Time 1 (parity false) :=
    ProjectedCensusFV2Stream.linear _ _ _ [false,true] (by intro p; cases p <;> decide)
  simpa [parity_eq] using thenRun u (applyTime _ t)

theorem sum {n : α → ℕ} (f : (i : α) → Fin (n i) → Bits (b i))
    (hb : NatTime x b) (hn : NatTime x n)
    (h : FieldTime (b := fun a : Index n => b a.val.1) (params x n)
      (fun a => f a.val.1 ⟨a.val.2,a.property⟩)) :
    FieldTime x (fun i => ∑ j, f i j) := by
  apply tab _ _ hb
  simp only [Finset.sum_apply]
  let d := fun a : Index b => n a.val.1
  let u := fun a : Index b => (⟨a.val.2,a.property⟩ : Fin (b a.val.1))
  apply reduceBits (α := Index b) (n := d) (fun a j => f a.val.1 j (u a)) (lift hn)
  let rev : Index d → Index n := fun a => ⟨(a.val.1.val.1,a.val.2),a.property⟩
  have pre := concat (params_spec (params x b) d).1 (lift (n := d) (params_spec x b).2)
  have args := thenRun pre (reindex h rev)
  exact coord (b := fun a : Index d => b (rev a).val.1)
    (v := fun a => f (rev a).val.1 ⟨(rev a).val.2,(rev a).property⟩)
    (j := fun a => u a.val.1) args (lift (n := d) (params_spec x b).1)

end ProjectedCensusFV2FieldSum

#print axioms ProjectedCensusFV2FieldSum.parity
#print axioms ProjectedCensusFV2FieldSum.parity_eq
#print axioms ProjectedCensusFV2FieldSum.reduceBits
#print axioms ProjectedCensusFV2FieldSum.sum
