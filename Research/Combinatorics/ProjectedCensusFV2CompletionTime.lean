module
public import Research.Combinatorics.ProjectedCensusFV2InsertTime

@[expose] public section
namespace ProjectedCensusFV2CompletionTime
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
open ProjectedCensusFV2RawTime (block)
variable {p j : α → ℕ} {r : (i : α) → ℕ → Vec (n i)}

theorem readRow (hr : Poly x (fun i => block (p i) (r i)))
    (hj : NatTime x j) (lt : ∀ i, j i < p i) : VT x (fun i => r i (j i)) := by
  have u := ProjectedCensusFV2EncodedLoop.access (fun i => List.range (p i))
    (fun i k => List.ofFn (r i k)) j (fun i => by simpa using lt i) hr hj
  simpa only [List.getElem_range] using u

def partialMatrix {n : ℕ} (r : ℕ → Vec n) (j : ℕ) :=
  if h : j ≤ n then complete r j h else identity n

theorem step (hn : NatTime x n) (hr : Poly x (fun i => block (p i) (r i)))
    (hj : NatTime x j) (lt : ∀ i, j i < p i) (le : ∀ i, p i ≤ n i)
    (h : MT x (fun i => partialMatrix (r i) (j i))) :
    MT x (fun i => partialMatrix (r i) (j i+1)) := by
  have e (i : α) : partialMatrix (r i) (j i+1) =
      insertRow (partialMatrix (r i) (j i)) (r i (j i)) ⟨j i,lt_of_lt_of_le (lt i) (le i)⟩ := by
    have a := lt_of_lt_of_le (lt i) (le i)
    simp only [partialMatrix,Nat.le_of_lt a,show j i+1 ≤ n i from a,dite_true,
      complete]
  simp only [e]
  exact ProjectedCensusFV2InsertTime.time hn h (readRow hr hj lt) hj

theorem time (hn : NatTime x n) (hp : NatTime x p) (le : ∀ i, p i ≤ n i)
    (hr : Poly x (fun i => block (p i) (r i))) :
    MT x (fun i => complete (r i) (p i) (le i)) := by
  let st := fun i k => wire (partialMatrix (r i) k)
  have e (i : α) : complete (r i) (p i) (le i) = partialMatrix (r i) (p i) := by
    simp only [partialMatrix,le i,dite_true]
  simp only [e]
  apply iterate p st _ hp _ (ProjectedCensusFV2GaussTime.capacity hn)
  · intro i t _
    simp only [st,ProjectedCensusFV2MatrixTime.length,encodeNat,List.length_append,
      List.length_replicate,List.length_singleton]
    omega
  · exact step (n := fun a : Index p => n a.val.1) (p := fun a => p a.val.1)
      (r := fun a => r a.val.1) (j := fun a => a.val.2)
      (context hn) (context hr) (fields x p st).1 (fun a => a.property)
      (fun a => le a.val.1) (fields x p st).2
  · simp only [st,partialMatrix,Nat.zero_le,dite_true,complete]
    exact unitTime hn

end ProjectedCensusFV2CompletionTime

#print axioms ProjectedCensusFV2CompletionTime.readRow
#print axioms ProjectedCensusFV2CompletionTime.partialMatrix
#print axioms ProjectedCensusFV2CompletionTime.step
#print axioms ProjectedCensusFV2CompletionTime.time
