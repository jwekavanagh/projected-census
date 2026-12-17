module
public import Research.Combinatorics.ProjectedCensusFV2FormTime

@[expose] public section
namespace ProjectedCensusFV2InsertTime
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
open ProjectedCensusFV2Gauss (form response replaceRow insertRow complete)
open ProjectedCensusFV2FormTime (VT test action)
open ProjectedCensusFV2PivotScan (Pos env pos up found)
open ProjectedCensusFV2MatrixOps (same selectRow swapTime)
variable {u : (i : α) → Vec (n i)}

theorem replaceTime (hn : NatTime x n) (h : MT x M) (hu : VT x u) (ha : IT x a) :
    MT x (fun i => replaceRow (M i) (u i) (a i)) := by
  apply assemble hn
  have e : IT (params x n) (n := fun p : Index n => n p.val.1)
      (fun p => ⟨p.val.2,p.property⟩) := (params_spec x n).1
  have s := same e (b := fun p : Index n => a p.val.1) (lift ha)
  have t := getRow (M := fun p : Index n => M p.val.1) (lift h) e
  simpa only [decide_eq_true_eq,replaceRow] using selectRow s
    (u := fun p => u p.val.1) (v := fun p => M p.val.1 ⟨p.val.2,p.property⟩) (lift hu) t

def chosen {n : ℕ} (M : Mat n n) (u : Vec n) (c : Fin n) :=
  (ProjectedCensusFV2Gauss.choose M u c).getD c

theorem locate (hn : NatTime x n) (h : MT x M) (hu : VT x u) (hc : IT x c) :
    IT x (fun i => chosen (M i) (u i) (c i)) := by
  apply ProjectedCensusFV2PivotScan.find hn hc (fun i j =>
    decide (c i ≤ j) && response (M i) (u i) (identity (n i) j))
  exact logic (· && ·) _ _ (leTime (up n hc) (pos x n))
    (test (n := fun p : Pos n => n p.1) (M := fun p => M p.1) (u := fun p => u p.1)
      (up n hn) (up n h) (up n hu) (pos x n))

theorem effect {n : ℕ} (M : Mat n n) (u : Vec n) (c : Fin n) :
    let a := chosen M u c
    insertRow M u c = if decide (c.val ≤ a.val) && response M u (identity n a)
      then rowOp (.swap c a) (replaceRow M u a) else M := by
  let f := fun j : Fin n => decide (c ≤ j) && response M u (identity n j)
  have e : ProjectedCensusFV2Gauss.choose M u c =
      if decide (c.val ≤ (chosen M u c).val) && response M u (identity n (chosen M u c))
        then some (chosen M u c) else none := found f c
  dsimp only
  rw [insertRow,e]
  split_ifs <;> rfl

theorem time (hn : NatTime x n) (h : MT x M) (hu : VT x u) (hc : IT x c) :
    MT x (fun i => insertRow (M i) (u i) (c i)) := by
  have a := locate hn h hu hc
  have p := logic (· && ·) _ _ (leTime hc a) (test hn h hu a)
  have v := swapTime hn (replaceTime hn h hu a) hc a
  simp only [MT,effect,apply_ite wire]
  exact conditional p v h

end ProjectedCensusFV2InsertTime

#print axioms ProjectedCensusFV2InsertTime.replaceTime
#print axioms ProjectedCensusFV2InsertTime.chosen
#print axioms ProjectedCensusFV2InsertTime.locate
#print axioms ProjectedCensusFV2InsertTime.effect
#print axioms ProjectedCensusFV2InsertTime.time
