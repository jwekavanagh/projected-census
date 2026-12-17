module
public import Research.Combinatorics.ProjectedCensusFV2FieldProduct

@[expose] public section
namespace ProjectedCensusFV2HashValue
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
open ProjectedCensusFV2FieldProduct (product powers)

def eval {m d : ℕ} (z a : Bits m) (u : Fin d → Bool) : Bits m :=
  ∑ j : Fin d, if u j then (mul z a)^[j.val] (unit m) else 0

theorem evalTime {d : α → ℕ} (u : (i : α) → Fin (d i) → Bool)
    (hz : FieldTime x z) (hv : FieldTime x v)
    (hu : Poly x (fun i => List.ofFn (u i))) :
    FieldTime x (fun i => eval (z i) (v i) (u i)) := by
  have hd : NatTime x d := by
    simpa only [List.length_ofFn] using thenRun hu (ProjectedCensusFV2UnaryMath.length _)
  unfold eval
  apply ProjectedCensusFV2FieldSum.sum _ (width hz) hd
  have p := powers (z := fun a : Index d => z a.val.1) (v := fun a => v a.val.1)
    (lift hz) (lift hv) (params_spec x d).1
  have e (a : Index d) : (List.ofFn (u a.val.1))[a.val.2]?.getD false =
      u a.val.1 ⟨a.val.2,a.property⟩ := by simp [a.property]
  have h := read (lift (n := d) hu) (params_spec x d).1
  simp only [e] at h
  have r := conditional h p (zero (lift (n := d) (width hz)))
  simp only [FieldTime,apply_ite word]
  exact r

theorem truncateTime {k : α → ℕ} (h : ∀ i, k i ≤ b i)
    (hk : NatTime x k) (hv : FieldTime x v) :
    FieldTime (b := k) x (fun i => ProjectedCensusFV2Projection.truncate (h i) (v i)) := by
  apply tab _ _ hk
  exact coord (v := fun a : Index k => v a.val.1)
    (j := fun a => ⟨a.val.2,lt_of_lt_of_le a.property (h a.val.1)⟩)
    (lift hv) (params_spec x k).1

theorem hashTime {d k : α → ℕ} (u : (i : α) → Fin (d i) → Bool) (h : ∀ i, k i ≤ b i)
    (hz : FieldTime x z) (hv : FieldTime x v) (hw : FieldTime x w)
    (hu : Poly x (fun i => List.ofFn (u i))) (hk : NatTime x k) :
    FieldTime (b := k) x (fun i => ProjectedCensusFV2Projection.truncate (h i)
      (mul (z i) (w i) (eval (z i) (v i) (u i)))) :=
  truncateTime h hk (product hz hw (evalTime u hz hv hu))

end ProjectedCensusFV2HashValue

#print axioms ProjectedCensusFV2HashValue.eval
#print axioms ProjectedCensusFV2HashValue.evalTime
#print axioms ProjectedCensusFV2HashValue.truncateTime
#print axioms ProjectedCensusFV2HashValue.hashTime
