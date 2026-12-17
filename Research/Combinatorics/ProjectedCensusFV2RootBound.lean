module
public import Research.Combinatorics.ProjectedCensusFV2LayerRootTime

@[expose] public section
namespace ProjectedCensusFV2RootBound
open ProjectedCensusFV2Triple hiding index step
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
open ProjectedCensusFV2DenseTime (DT dense transport read construct)
open ProjectedCensusFV2RootSearch (test leaf)
open ProjectedCensusFV2Frontier (Node descend children front finish)
open ProjectedCensusFV2RootTable (packed)
open ProjectedCensusFV2Roots (Bi face)
variable {q : (i : α) → Node (F (D i))} {l : (i : α) → List (Node (F (D i)))}
open ProjectedCensusFV2NodeTime (node valid single side done)
open ProjectedCensusFV2LayerRootTime (tape advance collect)
open ProjectedCensusFV2RootSearch (extract run)

def layer {D : Dim} (k b d : ℕ) (A : Table (F D)) :=
  front k d b ([],reduce k b A)

def budget (k b d t : ℕ) :=
  space (d*k+1) (2*d+1+space (k+1) (space (b+d*k+1) t))

section
variable {D : Dim} {k b : ℕ} {A : Table (F D)} {P : Bi (F D)}

theorem norm (k b : ℕ) (A : Table (F D)) :
    ProjectedCensusFV2RootTable.pack k b (reduce k b A) = reduce k b A := by
  funext i j
  simp +contextual [reduce,ProjectedCensusFV2RootTable.pack]

theorem invariant (k b d : ℕ) (A : Table (F D)) (q : Node (F D)) (hq : q ∈ layer k b d A) :
    valid k (b+d*k) q ∧ q.1.length = d := by
  induction d generalizing q with
  | zero =>
    simp [layer,front] at hq
    subst q
    simpa [valid] using norm k b A
  | succ d ih =>
    rw [layer,ProjectedCensusFV2Frontier.step] at hq
    obtain ⟨p,hp,e⟩ := List.mem_flatMap.mp hq
    have len := (ih p hp).2
    have sideOK (u : Bool) (eq : q ∈ descend k (b+d*k) p u) :
        valid k (b+(d+1)*k) q ∧ q.1.length = d+1 := by
      unfold descend at eq
      split at eq
      · obtain rfl := List.mem_singleton.mp eq
        rw [Nat.succ_mul,← Nat.add_assoc]
        exact ⟨norm _ _ _,by simp [len]⟩
      simp at eq
    exact (List.mem_append.mp e).elim (sideOK false) (sideOK true)

theorem size (hm : Models k b A P) (ne : P ≠ 0) (j d : ℕ) (le : j ≤ d) :
    (tape k (b+j*k) (layer k b j A)).length ≤ budget k b d D.val := by
  have w : (layer k b j A).length ≤ d*k+1 :=
    (ProjectedCensusFV2Frontier.width k j b ([],reduce k b A)).trans
      (Nat.add_le_add_right ((ProjectedCensusFV2RootSearch.extract_spec j hm ne).2.trans
        (Nat.mul_le_mul_right _ le)) _)
  unfold tape budget
  apply le_trans (ProjectedCensusFV2WordArray.size _ (2*d+1+space (k+1) (space (b+d*k+1) D.val)) ?_)
  · rw [List.length_map]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ w) _
  intro z hz
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
  rw [node,List.length_append,entry_length,(invariant _ _ _ _ _ hq).2]
  apply Nat.add_le_add (by omega)
  apply le_trans (ProjectedCensusFV2GridTime.size _ (fun _ => (ProjectedCensusFV2LongField.length _).le))
  unfold space
  gcongr
end

end ProjectedCensusFV2RootBound

#print axioms ProjectedCensusFV2RootBound.layer
#print axioms ProjectedCensusFV2RootBound.budget
#print axioms ProjectedCensusFV2RootBound.norm
#print axioms ProjectedCensusFV2RootBound.invariant
#print axioms ProjectedCensusFV2RootBound.size
