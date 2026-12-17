module
public import Research.Combinatorics.ProjectedCensusFV2MatrixOps

@[expose] public section
namespace ProjectedCensusFV2PivotTime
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
open Research.ProjectedCensus.BinaryLinear
open ProjectedCensusFV2UnaryEq (equal)
open ProjectedCensusFV2IterationData (iterate fields context)
open ProjectedCensusFV2UnaryMath (mul)
open ProjectedCensusFV2TupleQueries (listRange)
open ProjectedCensusFV2CoeffTime (leTime)
open ProjectedCensusFV2EveryTime (inputs)
variable {n : α → ℕ} {M N : (i : α) → Mat (n i) (n i)}
variable {a b c : (i : α) → Fin (n i)}
open ProjectedCensusFV2MatrixTime (MT IT wire assemble getRow cell unitTime enumeration)
open ProjectedCensusFV2MatrixOps (same selectRow swapTime xorTime)
open ProjectedCensusFV2PivotScan (pivot locate found)

def clearAt {n : ℕ} (M N : Mat n n) (c : Fin n) : Mat n n :=
  fun a => if (a != c) && M a c then ProjectedCensusFV2Gauss.plus (N a) (N c) else N a

theorem clearRow (hn : NatTime x n) (h : MT x M) (t : MT x N) (hc : IT x c) (ha : IT x a) :
    Poly x (fun i => List.ofFn (clearAt (M i) (N i) (c i) (a i))) := by
  have u : BitTime x (fun i => a i != c i) := by
    have eq (i : α) : (a i != c i) = !decide (a i = c i) := by rw [Bool.eq_iff_iff]; simp
    simpa only [eq] using logic (fun p _ => !p) _ _ (same ha hc) (same ha hc)
  exact selectRow (logic (· && ·) _ _ u (cell h ha hc))
    (xorTime hn (getRow t ha) (getRow t hc)) (getRow t ha)

theorem clearTime (hn : NatTime x n) (h : MT x M) (t : MT x N) (hc : IT x c) :
    MT x (fun i => clearAt (M i) (N i) (c i)) := by
  apply assemble hn
  exact clearRow (n := fun p : Index n => n p.val.1) (M := fun p => M p.val.1)
    (N := fun p => N p.val.1) (c := fun p => c p.val.1)
    (a := fun p => ⟨p.val.2,p.property⟩) (lift hn) (lift h) (lift t) (lift hc) (params_spec x n).1

theorem effect {n : ℕ} (M N : Mat n n) (c : Fin n) :
    let a := pivot M c
    let s := RowOp.swap c a
    matrixReplay (pivotPlan M c) N =
      if decide (c.val ≤ a.val) && M a c then clearAt (rowOp s M) (rowOp s N) c else N := by
  let f := fun i : Fin n => decide (c.val ≤ i.val) && M i c
  have e : (List.finRange n).find? f = if f (pivot M c) then some (pivot M c) else none :=
    found f c
  unfold pivotPlan
  dsimp only
  unfold f at e
  rw [e]
  split_ifs
  · let s := RowOp.swap c (pivot M c)
    let xs := (List.finRange n).filter (fun i => (i != c) && rowOp s M i c)
    have nd : xs.Nodup := List.Pairwise.filter _ (List.nodup_finRange n)
    have hc : c ∉ xs := by simp [xs]
    funext i j
    change matrixReplay (xs.map (fun a => RowOp.add a c)) (rowOp s N) i j =
      clearAt (rowOp s M) (rowOp s N) c i j
    rw [ProjectedCensusFV2Gauss.clear c xs nd hc]
    simp only [xs,List.mem_filter,List.mem_finRange,true_and,clearAt]
    split <;> rfl
  · rfl

theorem time (hn : NatTime x n) (h : MT x M) (t : MT x N) (hc : IT x c) :
    MT x (fun i => matrixReplay (pivotPlan (M i) (c i)) (N i)) := by
  have u := locate hn h hc
  have p := logic (· && ·) _ _ (leTime hc u) (cell h u hc)
  have v := clearTime hn (swapTime hn h hc u) (swapTime hn t hc u) hc
  simp only [MT,effect,apply_ite wire]
  exact conditional p v t

end ProjectedCensusFV2PivotTime

#print axioms ProjectedCensusFV2PivotTime.clearAt
#print axioms ProjectedCensusFV2PivotTime.clearRow
#print axioms ProjectedCensusFV2PivotTime.clearTime
#print axioms ProjectedCensusFV2PivotTime.effect
#print axioms ProjectedCensusFV2PivotTime.time
