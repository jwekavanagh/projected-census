module
public import Research.Combinatorics.ProjectedCensusFV2PivotTime

@[expose] public section
namespace ProjectedCensusFV2GaussTime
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

def state {n : ℕ} (M : Mat n n) : ℕ → Mat n n × Mat n n
  | 0 => (M,identity n)
  | k+1 =>
    let p := state M k
    if h : k < n then
      let ops := pivotPlan p.1 ⟨k,h⟩
      (matrixReplay ops p.1,matrixReplay ops p.2)
    else p

theorem finalState {n : ℕ} (M : Mat n n) :
    (state M n).2 = inverseMatrix (gaussPlan M) := by
  have inv (k : ℕ) (h : k ≤ n) :
      matrixReplay (plan ((List.finRange n).drop k) (state M k).1) (state M k).2 =
        inverseMatrix (gaussPlan M) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have p := ih (by omega)
      have lt : k < (List.finRange n).length := by simpa using h
      rw [List.drop_eq_getElem_cons lt,List.getElem_finRange,plan,
        ProjectedCensusFV2Gauss.replay_append] at p
      simp only [state,show k < n from h,dite_true]
      exact p
  have d : (List.finRange n).drop n = [] := List.drop_eq_nil_of_le (by simp)
  simpa [d,plan,matrixReplay] using inv n le_rfl

def frame {n : ℕ} (p : Mat n n × Mat n n) := entry (wire p.1) ++ wire p.2

theorem stepTime (hn : NatTime x n) (hc : IT x c)
    (h : Poly x (fun i => frame (state (M i) (c i).val))) :
    Poly x (fun i => frame (state (M i) ((c i).val+1))) := by
  let p := fun i => state (M i) (c i).val
  let u := fun i => wire (p i).1
  let v := fun i => wire (p i).2
  have l : MT x (fun i => (p i).1) := thenRun h (first u v)
  have r : MT x (fun i => (p i).2) := thenRun h (second u v)
  simp only [state,Fin.isLt,dite_true]
  exact pair (ProjectedCensusFV2PivotTime.time hn l l hc)
    (ProjectedCensusFV2PivotTime.time hn l r hc)

theorem capacity (hn : NatTime x n) : NatTime x (fun i => n i * (2*n i+2)+1) := by
  have t (k : ℕ) : NatTime x (fun _ => k) := constant _ _
  exact plus _ _ (mul _ _ hn (plus _ _ (mul _ _ (t 2) hn) (t 2))) (t 1)

theorem run (hn : NatTime x n) (h : MT x M) :
    Poly x (fun i => frame (state (M i) (n i))) := by
  let st := fun i k => frame (state (M i) k)
  have u := capacity hn
  apply iterate n st _ hn (pair h (unitTime hn)) (pair u u)
  · intro i t _
    simp only [st,frame,List.length_append,entry_length,ProjectedCensusFV2MatrixTime.length,
      encodeNat,List.length_replicate,List.length_singleton]
    omega
  · exact stepTime (n := fun p : Index n => n p.val.1) (M := fun p => M p.val.1)
      (c := fun p => ⟨p.val.2,p.property⟩) (context hn) (fields x n st).1 (fields x n st).2

theorem inverse (hn : NatTime x n) (h : MT x M) :
    MT x (fun i => inverseMatrix (gaussPlan (M i))) := by
  simp only [← finalState]
  let p := fun i => state (M i) (n i)
  exact thenRun (run hn h) (second (fun i => wire (p i).1) (fun i => wire (p i).2))

end ProjectedCensusFV2GaussTime

#print axioms ProjectedCensusFV2GaussTime.state
#print axioms ProjectedCensusFV2GaussTime.finalState
#print axioms ProjectedCensusFV2GaussTime.frame
#print axioms ProjectedCensusFV2GaussTime.stepTime
#print axioms ProjectedCensusFV2GaussTime.capacity
#print axioms ProjectedCensusFV2GaussTime.run
#print axioms ProjectedCensusFV2GaussTime.inverse
