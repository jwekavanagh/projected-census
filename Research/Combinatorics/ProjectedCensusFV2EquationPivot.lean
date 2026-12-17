module
public import Research.Combinatorics.ProjectedCensusFV2PivotList

@[expose] public section
namespace ProjectedCensusFV2EquationPivot
open ProjectedCensusFV2Triple hiding index
open ProjectedCensusFV2WireCodec ProjectedCensusFV2Time
open ProjectedCensusFV2Transducer hiding Table
open ProjectedCensusFV2Envelope (Bound num input entry)
open ProjectedCensusFV2PolyLoop
open ProjectedCensusFV8C (encodeNat)
open ProjectedCensusFV8F (msbValue)
open ProjectedCensusFV2Stream (scan)
open ProjectedCensusFV2PairPoly hiding carry
open ProjectedCensusFV8G (word_length word_value)
variable {α : Type} {x : α → Word}
open ProjectedCensusFV2UnaryParts (pieces)
open ProjectedCensusFV2SkipBits (plus)
open ProjectedCensusFV2Envelope (serialize reply_count)
open ProjectedCensusFV2RangeLoop (Index params generate)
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
open ProjectedCensusFV2FieldWire (word FieldTime)

open ProjectedCensusFV8G (Verifier acceptB Accept acceptB_spec)
open ProjectedCensusFV2UnaryMath (mul power)
variable {m t j : α → ℕ} {u : α → Word}
open ProjectedCensusFV2Appendix (field cap)
open ProjectedCensusFV2ModulusTime (selectTime)
open ProjectedCensusFV2IterationData (iterate fields context inputAt)
open ProjectedCensusFV2ForcedTupleTime (list)
open ProjectedCensusFV2EveryTime (inputs)
open ProjectedCensusFV2ConvolutionTime (diff)
open ProjectedCensusFV2UnaryEq (equal)
open ProjectedCensusFV2CoeffTime (leTime)
open ProjectedCensusFV2StepCases (splitTime)
variable {n k d : α → ℕ}
open ProjectedCensusFV2LongField (Dim F raw code FT Ready move zero one add sub times pow)
variable {D : α → Dim} {a c : (i : α) → F (D i)}
open ProjectedCensusFV2LongOperations (same choose divide sum elements)
open ProjectedCensusFV2MatrixTime (IT)

open ProjectedCensusFV2WordArray (array build space arraySize spaceTime constTime inc carry)
open ProjectedCensusFV2GridTime (Cell Grid LTm coords loc matrix make access)
open ProjectedCensusFV2Kernel (basis solve eliminate solution)
open ProjectedCensusFV2Interpolation (row powers interpolate)
variable {p r : (i : α) → Cell (k i) (b i)}
open ProjectedCensusFV2RowTime (Coeff Basis VT BT vector table entryTime vectorTime functional)
variable {u : (i : α) → Coeff (D i) (k i) (b i)} {B : (i : α) → Basis (D i) (k i) (b i)}
open ProjectedCensusFV2AffineFilter (filterTime)
variable {J : (i : α) → List (Cell (k i) (b i))}
open ProjectedCensusFV2PivotList (AT order active)

def pivot {D : Dim} {k b : ℕ} (a c : F D) (J : List (Cell k b)) (B : Basis D k b) :=
  J.find? (fun p => decide (functional b a c (B p) ≠ 0))

def start {k b : ℕ} (hk : 0 < k) (hb : 0 < b) : Cell k b := (⟨0,hk⟩,⟨0,hb⟩)

theorem noneEq {Y : Type} [DecidableEq Y] (l : List Y) (p : Y → Bool) :
    decide (l.find? p = none) = l.all (fun i => !p i) := by
  rw [Bool.eq_iff_iff,decide_eq_true_eq,List.find?_eq_none,List.all_eq_true]
  simp

theorem time (h : Ready x D) (hk : NatTime x k) (hb : NatTime x b)
    (pk : ∀ i, 0 < k i) (pb : ∀ i, 0 < b i)
    (ha : FT x a) (hc : FT x c) (hj : AT x J) (ht : BT x B) :
    let f := fun i => pivot (a i) (c i) (J i) (B i)
    BitTime x (fun i => decide (f i = none)) ∧
      LTm x (fun i => (f i).getD (start (pk i) (pb i))) := by
  let I := Σ i, Cell (k i) (b i)
  let r := fun i : I => i.1
  let y := fun i : I => loc i.2
  let p := fun i j => decide (functional (b i) (a i) (c i) (B i j) ≠ 0)
  have u := first (x ∘ r) y
  have g := move h r u
  have v := vectorTime (B := fun i => B (r i)) (p := fun i : I => i.2)
    (thenRun u (reindex ht r)) (second (x ∘ r) y)
  have t := ProjectedCensusFV2RowTime.time g (thenRun u (reindex hk r))
    (thenRun u (reindex hb r)) (a := fun i => a (r i)) (c := fun i => c (r i))
    (thenRun u (reindex ha r)) (thenRun u (reindex hc r)) v
  have hp : BitTime (inputs x (fun i => @loc (k i) (b i))) (fun i => p i.1 i.2) := by
    simp only [p,ne_eq,decide_not]
    exact negate (same t (zero g))
  dsimp only [pivot]
  constructor
  · simp only [noneEq]
    exact ProjectedCensusFV2EveryTime.all J (fun _ => loc) _ hj (negate hp)
  · exact ProjectedCensusFV2EveryTime.choose J (fun _ => loc) p
      (fun i => start (pk i) (pb i)) hj hp (constant _ (encodeNat 0 ++ encodeNat 0))

end ProjectedCensusFV2EquationPivot

#print axioms ProjectedCensusFV2EquationPivot.pivot
#print axioms ProjectedCensusFV2EquationPivot.start
#print axioms ProjectedCensusFV2EquationPivot.noneEq
#print axioms ProjectedCensusFV2EquationPivot.time
