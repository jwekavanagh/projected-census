module
public import Research.Combinatorics.ProjectedCensusFV2MatrixFamily

@[expose] public section
namespace ProjectedCensusFV2BalancedUse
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
open ProjectedCensusFV2RawTime (widthTime)
open ProjectedCensusFV2Uniform (tables)
open ProjectedCensusFV2Inverse (matrices width count scale)
open ProjectedCensusFV2MatrixFamily (bank completed paired)
open ProjectedCensusFV2Gauss (headVec project)
variable {m j : α → ℕ}

def family (m n : ℕ) := matrices (tables m) (width m) n

def projectBy {n : ℕ} (M : Mat n n) (p : ℕ) (h : p ≤ n) (v : Vec n) :=
  headVec p h (matVec M v)

theorem index (hm : NatTime x m) (hn : NatTime x n) (le : ∀ i, width (m i) ≤ n i)
    (hj : NatTime x j) (lt : ∀ i, j i < (family (m i) (n i)).length) :
    MT x (fun i => (family (m i) (n i))[j i]'(lt i)) :=
  ProjectedCensusFV2EncodedLoop.access (β := fun i => Mat (n i) (n i))
    (fun i => family (m i) (n i)) (fun _ => wire) j lt (completed hm hn le) hj

theorem head {p : α → ℕ} (hp : NatTime x p) (le : ∀ i, p i ≤ n i) (hu : VT x u) :
    VT x (fun i => headVec (p i) (le i) (u i)) := by
  apply tab _ _ hp
  have e (a : Index p) : extend (u a.val.1) a.val.2 =
      headVec (p a.val.1) (le a.val.1) (u a.val.1) ⟨a.val.2,a.property⟩ := by
    rw [extend,dite_eq_left (lt_of_lt_of_le a.property (le a.val.1))]
    rfl
  simpa only [e] using ProjectedCensusFV2FourTime.coord (n := fun a : Index p => n a.val.1)
    (z := fun a => u a.val.1) (lift hu) (params_spec x p).1

theorem applyAt (hm : NatTime x m) (hn : NatTime x n) (le : ∀ i, width (m i) ≤ n i)
    (hj : NatTime x j) (lt : ∀ i, j i < (family (m i) (n i)).length) (hu : VT x u) :
    let A := fun i => (family (m i) (n i))[j i]'(lt i)
    VT x (fun i => matVec (A i) (u i)) ∧
    VT x (fun i => projectBy (A i) (width (m i)) (le i) (u i)) ∧
    VT x (fun i => matVec (inverseMatrix (gaussPlan (A i))) (u i)) := by
  have t := index hm hn le hj lt
  have f := action hn t hu
  exact ⟨f,head (widthTime hm) le f,action hn (ProjectedCensusFV2GaussTime.inverse hn t) hu⟩

end ProjectedCensusFV2BalancedUse

#print axioms ProjectedCensusFV2BalancedUse.family
#print axioms ProjectedCensusFV2BalancedUse.projectBy
#print axioms ProjectedCensusFV2BalancedUse.index
#print axioms ProjectedCensusFV2BalancedUse.head
#print axioms ProjectedCensusFV2BalancedUse.applyAt
