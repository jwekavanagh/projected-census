module
public import Research.Combinatorics.ProjectedCensusFV2PivotScan

@[expose] public section
namespace ProjectedCensusFV2MatrixOps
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

theorem same (ha : IT x a) (hb : IT x b) :
    BitTime x (fun i => decide (a i = b i)) := by
  simp only [Fin.ext_iff]
  exact equal _ _ ha hb

theorem selectRow {u v : (i : α) → Vec (n i)} {p : α → Bool} (hp : BitTime x p)
    (hu : Poly x (fun i => List.ofFn (u i))) (hv : Poly x (fun i => List.ofFn (v i))) :
    Poly x (fun i => List.ofFn (if p i then u i else v i)) := by
  have e (i : α) : List.ofFn (if p i then u i else v i) =
      if p i then List.ofFn (u i) else List.ofFn (v i) := by cases p i <;> rfl
  simp only [e]
  exact conditional hp hu hv

theorem swapped (h : MT x M) (ha : IT x a) (hb : IT x b) (hc : IT x c) :
    Poly x (fun i => List.ofFn (rowOp (.swap (a i) (b i)) (M i) (c i))) := by
  have e (i : α) : rowOp (.swap (a i) (b i)) (M i) (c i) =
      if c i = a i then M i (b i) else if c i = b i then M i (a i) else M i (c i) := by
    funext j
    simp only [rowOp,act]
    split_ifs <;> rfl
  simp only [e]
  simpa only [decide_eq_true_eq] using selectRow (same hc ha) (getRow h hb)
    (selectRow (same hc hb) (getRow h ha) (getRow h hc))

theorem swapTime (hn : NatTime x n) (h : MT x M) (ha : IT x a) (hb : IT x b) :
    MT x (fun i => rowOp (.swap (a i) (b i)) (M i)) := by
  apply assemble hn
  exact swapped (n := fun p : Index n => n p.val.1) (M := fun p => M p.val.1)
    (a := fun p => a p.val.1) (b := fun p => b p.val.1)
    (c := fun p => ⟨p.val.2,p.property⟩) (lift h) (lift ha) (lift hb) (params_spec x n).1

theorem xorTime {u v : (i : α) → Vec (n i)} (hn : NatTime x n)
    (hu : Poly x (fun i => List.ofFn (u i))) (hv : Poly x (fun i => List.ofFn (v i))) :
    Poly x (fun i => List.ofFn (ProjectedCensusFV2Gauss.plus (u i) (v i))) := by
  have t (w : (i : α) → Vec (n i)) (hw : Poly x (fun i => List.ofFn (w i))) :
      BitTime (params x n) (fun p => w p.val.1 ⟨p.val.2,p.property⟩) := by
    have d (p : Index n) : extend (w p.val.1) p.val.2 = w p.val.1 ⟨p.val.2,p.property⟩ :=
      dite_eq_left p.property
    simpa only [d] using ProjectedCensusFV2FourTime.coord
      (n := fun p : Index n => n p.val.1) (z := fun p => w p.val.1) (lift hw) (params_spec x n).1
  exact tab _ _ hn (logic (· != ·) _ _ (t u hu) (t v hv))

end ProjectedCensusFV2MatrixOps

#print axioms ProjectedCensusFV2MatrixOps.same
#print axioms ProjectedCensusFV2MatrixOps.selectRow
#print axioms ProjectedCensusFV2MatrixOps.swapped
#print axioms ProjectedCensusFV2MatrixOps.swapTime
#print axioms ProjectedCensusFV2MatrixOps.xorTime
