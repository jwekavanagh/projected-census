module
public import Research.Combinatorics.ProjectedCensusFV2EliminateTime

@[expose] public section
namespace ProjectedCensusFV2PivotList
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

def active {k b : ℕ} (l : List (Cell k b)) := serialize (l.map loc)

abbrev AT (x : α → Word) {k b : α → ℕ} (J : (i : α) → List (Cell (k i) (b i))) :=
  Poly x (fun i => active (J i))

def order (k b : ℕ) : List (Cell k b) := List.ofFn finProdFinEquiv.symm

theorem initial (hk : NatTime x k) (hb : NatTime x b) (pos : ∀ i, 0 < b i) :
    AT x (fun i => order (k i) (b i)) := by
  let n := fun i => k i * b i
  have hn := mul _ _ hk hb
  have j := (params_spec x n).1
  have a := ProjectedCensusFV2RoundTime.quotient j (lift hb) (fun i => pos i.val.1)
  have d := diff j (mul _ _ (lift hb) a)
  simp only [AT,active,order,List.map_ofFn,Function.comp_def]
  apply list n _ hn
  have e (i : Index n) : i.val.2 - b i.val.1 * (i.val.2 / b i.val.1) = i.val.2 % b i.val.1 :=
    Nat.mod_eq_sub_mul_div.symm
  simp only [e] at d
  exact concat a d

theorem remove {Y : Type} [DecidableEq Y] (l : List Y) (h : l.Nodup) (p : Y) :
    l.erase p = l.filter (fun j => decide (j ≠ p)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have v := List.nodup_cons.mp h
    by_cases e : a = p
    · subst a
      have eq : l.filter (fun j => decide (j ≠ p)) = l :=
        List.filter_eq_self.mpr (fun j hj => decide_eq_true (fun eq => v.1 (eq ▸ hj)))
      simp only [List.erase_cons_head,List.filter_cons,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,ite_false]
      exact eq.symm
    · simp [e,ih v.2]

theorem erase (h : AT x J) (nd : ∀ i, (J i).Nodup) (hp : LTm x p) :
    AT x (fun i => (J i).erase (p i)) := by
  simp only [AT,fun i => remove (J i) (nd i) (p i)]
  apply filterTime J (fun _ => loc) _ h
  let I := Σ i, Cell (k i) (b i)
  let a := fun q : I => x q.1
  let b' := fun q : I => loc q.2
  have g := ProjectedCensusFV2GridTime.eq (p := fun q : I => q.2) (r := fun q => p q.1)
    (second a b') (thenRun (first a b') (reindex hp Sigma.fst))
  simp only [ne_eq,decide_not]
  exact negate g

end ProjectedCensusFV2PivotList

#print axioms ProjectedCensusFV2PivotList.active
#print axioms ProjectedCensusFV2PivotList.order
#print axioms ProjectedCensusFV2PivotList.initial
#print axioms ProjectedCensusFV2PivotList.remove
#print axioms ProjectedCensusFV2PivotList.erase
