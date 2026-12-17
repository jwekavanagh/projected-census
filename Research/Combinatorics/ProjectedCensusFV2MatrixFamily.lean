module
public import Research.Combinatorics.ProjectedCensusFV2CompletionTime

@[expose] public section
namespace ProjectedCensusFV2MatrixFamily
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
open ProjectedCensusFV2RawTime (block widthTime)
open ProjectedCensusFV2Uniform (tables)
open ProjectedCensusFV2Inverse (matrices width)
variable {m : α → ℕ}

def bank {n : ℕ} (l : List (Mat n n)) := serialize (l.map wire)

theorem completed (hm : NatTime x m) (hn : NatTime x n) (le : ∀ i, width (m i) ≤ n i) :
    Poly x (fun i => bank (matrices (tables (m i)) (width (m i)) (n i))) := by
  let β := fun i => ℕ → Vec (n i)
  let enc := fun i => block (n := n i) (width (m i))
  let y := inputs x (β := β) enc
  have a : Poly y (fun p => x p.1) :=
    first (fun p : Σ i, β i => x p.1) (fun p => enc p.1 p.2)
  have b : Poly y (fun p => enc p.1 p.2) :=
    second (fun p : Σ i, β i => x p.1) (fun p => enc p.1 p.2)
  simp only [bank,matrices,le,dite_true,List.map_map,Function.comp_def]
  exact ProjectedCensusFV2EncodedLoop.transform (β := β) (fun i => tables (m i) (n i)) enc
    (fun i r => wire (complete r (width (m i)) (le i))) (ProjectedCensusFV2RawTime.time hm hn)
    (ProjectedCensusFV2CompletionTime.time (n := fun p : Σ i, β i => n p.1)
      (p := fun p => width (m p.1)) (r := fun p => p.2)
      (thenRun a (reindex hn Sigma.fst)) (thenRun a (reindex (widthTime hm) Sigma.fst))
      (fun p => le p.1) b)

abbrev Item (n : α → ℕ) := Σ i, Mat (n i) (n i)
def onMatrix (x : α → Word) (n : α → ℕ) :=
  inputs x (β := fun i => Mat (n i) (n i)) (fun _ => wire)

theorem liftMatrix (n : α → ℕ) {y : α → Word} (h : Poly x y) :
    Poly (onMatrix x n) (fun p => y p.1) :=
  thenRun (first (fun p : Item n => x p.1) (fun p => wire p.2)) (reindex h Sigma.fst)

theorem current (x : α → Word) (n : α → ℕ) :
    MT (onMatrix x n) (n := fun p : Item n => n p.1) (fun p => p.2) :=
  second (fun p : Item n => x p.1) (fun p => wire p.2)

theorem paired (hm : NatTime x m) (hn : NatTime x n) (le : ∀ i, width (m i) ≤ n i) :
    Poly x (fun i => serialize ((matrices (tables (m i)) (width (m i)) (n i)).map
      (fun A => entry (wire A) ++ wire (inverseMatrix (gaussPlan A))))) :=
  ProjectedCensusFV2EncodedLoop.transform (β := fun i => Mat (n i) (n i))
    (fun i => matrices (tables (m i)) (width (m i)) (n i)) (fun _ => wire)
    (fun _ A => entry (wire A) ++ wire (inverseMatrix (gaussPlan A))) (completed hm hn le)
    (pair (current x n) (ProjectedCensusFV2GaussTime.inverse (liftMatrix n hn) (current x n)))

end ProjectedCensusFV2MatrixFamily

#print axioms ProjectedCensusFV2MatrixFamily.bank
#print axioms ProjectedCensusFV2MatrixFamily.completed
#print axioms ProjectedCensusFV2MatrixFamily.onMatrix
#print axioms ProjectedCensusFV2MatrixFamily.liftMatrix
#print axioms ProjectedCensusFV2MatrixFamily.current
#print axioms ProjectedCensusFV2MatrixFamily.paired
