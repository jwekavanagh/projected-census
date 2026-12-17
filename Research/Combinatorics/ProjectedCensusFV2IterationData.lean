module
public import Research.Combinatorics.ProjectedCensusFV2WordOps

public import Research.Combinatorics.ProjectedCensusFV2TupleClock
@[expose] public section
namespace ProjectedCensusFV2IterationData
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

def inputAt (x : α → Word) (n : α → ℕ) (s : α → ℕ → Word) (a : Index n) :=
  entry (x a.val.1) ++ (encodeNat a.val.2 ++ s a.val.1 a.val.2)

variable {n : α → ℕ} {s : α → ℕ → Word}

theorem context {y : α → Word} (h : Poly x y) :
    Poly (inputAt x n s) (fun a => y a.val.1) :=
  thenRun (first (fun a : Index n => x a.val.1)
    (fun a => encodeNat a.val.2 ++ s a.val.1 a.val.2)) (reindex h (fun a : Index n => a.val.1))

theorem fields (x : α → Word) (n : α → ℕ) (s : α → ℕ → Word) :
    Poly (inputAt x n s) (fun a => encodeNat a.val.2) ∧
    Poly (inputAt x n s) (fun a => s a.val.1 a.val.2) :=
  pieces _ _ (second (fun a : Index n => x a.val.1)
    (fun a => encodeNat a.val.2 ++ s a.val.1 a.val.2))

theorem iterate (n : α → ℕ) (s : α → ℕ → Word) (pad : α → Word)
    (hn : Poly x (fun i => encodeNat (n i))) (hs : Poly x (fun i => s i 0))
    (hp : Poly x pad) (size : ∀ i j, j ≤ n i → (s i j).length ≤ (pad i).length)
    (step : Poly (inputAt x n s) (fun a => s a.val.1 (a.val.2+1))) :
    Poly x (fun i => s i (n i)) := by
  let st := fun i j => entry (pad i) ++ (entry (x i) ++ (encodeNat j ++ s i j))
  have startState : Poly x (fun i => st i 0) :=
    pair hp (pair (ident x) (concat (constant _ (encodeNat 0)) hs))
  let p := fun a : Index n => pad a.val.1
  have c := second p (inputAt x n s)
  have v := thenRun c (fields x n s).1
  have f : Poly (fun a : Index n => st a.val.1 a.val.2) (fun a => st a.val.1 (a.val.2+1)) := by
    have e (j : ℕ) : encodeNat (j+1) = [true] ++ encodeNat j := by
      rw [encodeNat,List.replicate_succ]; rfl
    simp only [st,e]
    exact pair (first p (inputAt x n s)) (pair (thenRun c (context (ident x)))
      (concat (concat (constant _ [true]) v) (thenRun c step)))
  have u := bounded n st (2*input)
    (by
      intro i j hj
      change _ ≤ 2*(encodeNat (n i) ++ st i 0).length
      have := size i j hj
      simp only [st,List.length_append,entry_length,encodeNat,List.length_replicate,
        List.length_singleton]
      omega) f
  have y := thenRun (concat hn startState) u
  have a := thenRun y (second pad _)
  have b := thenRun a (second x _)
  exact (pieces n _ b).2

end ProjectedCensusFV2IterationData

#print axioms ProjectedCensusFV2IterationData.inputAt
#print axioms ProjectedCensusFV2IterationData.context
#print axioms ProjectedCensusFV2IterationData.fields
#print axioms ProjectedCensusFV2IterationData.iterate
