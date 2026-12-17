module
public import Research.Combinatorics.ProjectedCensusFV2InterpolateTime

@[expose] public section
namespace ProjectedCensusFV2PascalTime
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
open ProjectedCensusFV2RangeLoop (Index params row generate)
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
open ProjectedCensusFV2RootTable (Table Models translate columns orderX child reduce)
open ProjectedCensusFV2EquationStep (agree)
variable {A : (i : α) → Table (F (D i))}

def row (D : Dim) (m n : ℕ) (j : Fin (m+1)) := code (n.choose j.val : F D)

theorem next (h : Ready x D) (hm : NatTime x m)
    (hr : Poly x (fun i => array (row (D i) (m i) (n i)))) :
    Poly x (fun i => array (row (D i) (m i) (n i+1))) := by
  apply build (inc hm)
  intro β r y j hy hj
  let l := fun i => (⟨(j i).val-1,by have := (j i).isLt; omega⟩ : Fin (m (r i)+1))
  have read (p : (i : β) → Fin (m (r i)+1)) (hp : IT y p) :
      FT (D := D ∘ r) y (fun i => ((n (r i)).choose (p i).val : F (D (r i)))) :=
    ProjectedCensusFV2WordArray.get (fun i => row (D (r i)) (m (r i)) (n (r i)))
      (thenRun hy (reindex hr r)) p hp
  have v := read j hj
  have u := read l (diff hj (constTime _ 1))
  refine agree (choose (equal _ _ hj (constTime _ 0)) v (add u v)) ?_
  intro i
  simp only [row,l,decide_eq_true_eq]
  cases (j i).val <;> simp [Nat.choose_succ_succ]

theorem time (h : Ready x D) (hn : NatTime x n) (hm : NatTime x m) :
    FT (D := D) x (fun i => ((n i).choose (m i) : F (D i))) := by
  let s := fun i j => array (row (D i) (m i) j)
  have init : Poly x (fun i => s i 0) := by
    apply build (inc hm) (g := fun i => row (D i) (m i) 0)
    intro β r y j hy hj
    have g := move h r hy
    refine agree (choose (equal _ _ hj (constTime _ 0)) (one g) (zero g)) ?_
    intro i
    simp only [row,decide_eq_true_eq]
    cases (j i).val <;> simp
  have a : Poly x (fun i => s i (n i)) := by
    apply iterate n s _ hn init (spaceTime (inc hm) h.1)
    · intro i j _
      apply le_trans (arraySize _ (fun _ => (ProjectedCensusFV2LongField.length _).le))
      simp [encodeNat]
    let r := fun i : Index n => i.val.1
    exact next (move h r (context (ident x))) (m := m ∘ r) (n := fun i => i.val.2)
      (context hm) (fields x n s).2
  exact ProjectedCensusFV2WordArray.get (fun i => row (D i) (m i) (n i)) a
    (fun i => ⟨m i,Nat.lt_succ_self _⟩) hm

end ProjectedCensusFV2PascalTime

#print axioms ProjectedCensusFV2PascalTime.row
#print axioms ProjectedCensusFV2PascalTime.next
#print axioms ProjectedCensusFV2PascalTime.time
