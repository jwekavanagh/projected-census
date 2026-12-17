module
public import Research.Combinatorics.ProjectedCensusFV2IterationData

@[expose] public section
namespace ProjectedCensusFV2BitTab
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

abbrev NatTime (x : α → Word) (n : α → ℕ) := Poly x (fun i => encodeNat (n i))
abbrev BitTime (x : α → Word) (b : α → Bool) := Poly x (fun i => [b i])

variable {n : α → ℕ}

theorem lift {y : α → Word} (h : Poly x y) :
    Poly (params x n) (fun a => y a.val.1) :=
  thenRun (params_spec x n).2 (reindex h (fun a : Index n => a.val.1))

theorem row_bits (b : ℕ → Bool) (m : ℕ) :
    (List.range m).flatMap (fun j => [b j]) = List.ofFn (fun j : Fin m => b j.val) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ,List.flatMap_append,ih,List.ofFn_succ',List.concat_eq_append]
    rfl

theorem tab (n : α → ℕ) (f : (i : α) → Fin (n i) → Bool) (hn : NatTime x n)
    (h : BitTime (params x n) (fun a => f a.val.1 ⟨a.val.2,a.property⟩)) :
    Poly x (fun i => List.ofFn (f i)) := by
  let g := fun i j => if u : j < n i then f i ⟨j,u⟩ else false
  have b (a : Index n) : g a.val.1 a.val.2 = f a.val.1 ⟨a.val.2,a.property⟩ := by simp [g,a.property]
  have u := generate n (fun i j => [g i j]) hn (by
    unfold ProjectedCensusFV2RangeLoop.Pointwise
    simp only [b]
    exact h)
  simpa only [row,row_bits,g,Fin.isLt,dite_true] using u

theorem read {w : α → Word} (hw : Poly x w) (hn : NatTime x n) :
    BitTime x (fun i => (w i)[n i]?.getD false) := by
  have h : Time 1 (ProjectedCensusFV2TruthTable.firstBit false) :=
    ProjectedCensusFV2Stream.linear _ _ _ [false,true] (by intro i; cases i <;> decide)
  simpa [ProjectedCensusFV2TruthTable.first_eq] using
    thenRun (ProjectedCensusFV2SkipBits.drop n w hn hw) (applyTime _ h)

theorem logic (f : Bool → Bool → Bool) (a b : α → Bool) (ha : BitTime x a) (hb : BitTime x b) :
    BitTime x (fun i => f (a i) (b i)) := by
  have single (c : Bool) : BitTime x (fun i => f c (b i)) := by
    have e (i : α) : [f c (b i)] = if b i then [f c true] else [f c false] := by
      cases b i <;> rfl
    simp only [BitTime,e]
    exact conditional hb (constant _ _) (constant _ _)
  have e (i : α) : [f (a i) (b i)] = if a i then [f true (b i)] else [f false (b i)] := by
    cases a i <;> rfl
  simp only [BitTime,e]
  exact conditional ha (single true) (single false)

end ProjectedCensusFV2BitTab

#print axioms ProjectedCensusFV2BitTab.lift
#print axioms ProjectedCensusFV2BitTab.row_bits
#print axioms ProjectedCensusFV2BitTab.tab
#print axioms ProjectedCensusFV2BitTab.read
#print axioms ProjectedCensusFV2BitTab.logic
