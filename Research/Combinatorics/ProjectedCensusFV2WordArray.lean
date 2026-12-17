module
public import Research.Combinatorics.ProjectedCensusFV2LongOperations

@[expose] public section
namespace ProjectedCensusFV2WordArray
open ProjectedCensusFV2Triple hiding index
open ProjectedCensusFV2WireCodec ProjectedCensusFV2Time
open ProjectedCensusFV2Transducer hiding Table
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


def array {n : ℕ} (f : Fin n → Word) := serialize (List.ofFn f)

variable {g : (i : α) → Fin (n i) → Word}

theorem build (hn : NatTime x n)
    (h : ∀ {β : Type} (r : β → α) {y : β → Word} (j : (i : β) → Fin (n (r i))),
      Poly y (fun i => x (r i)) → IT y j → Poly y (fun i => g (r i) (j i))) :
    Poly x (fun i => array (g i)) :=
  list n g hn (h (fun i : Index n => i.val.1) (fun i => ⟨i.val.2,i.property⟩)
    (params_spec x n).2 (params_spec x n).1)

theorem get (g : (i : α) → Fin (n i) → Word) (h : Poly x (fun i => array (g i)))
    (j : (i : α) → Fin (n i)) (hj : IT x j) : Poly x (fun i => g i (j i)) := by
  have lt (i : α) : (j i).val < (List.ofFn (g i)).length := by simp
  simpa only [List.getElem_ofFn,Fin.eta] using thenRun (concat hj h)
    (ProjectedCensusFV2ListAccess.get (fun i => List.ofFn (g i)) (fun i => (j i).val) lt)

def space (n b : ℕ) := n*(2*b+2)+1

theorem size (l : List Word) (b : ℕ) (h : ∀ w ∈ l, List.length w ≤ b) :
    (serialize l).length ≤ space l.length b :=
  ProjectedCensusFV2TupleClock.length_le l b h

theorem arraySize {n b : ℕ} (g : Fin n → Word) (h : ∀ j, (g j).length ≤ b) :
    (array g).length ≤ space n b := by
  unfold array
  apply le_trans (size _ b ?_)
  · rw [List.length_ofFn]
  · intro w hw
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
    exact h i

theorem constTime (x : α → Word) (m : ℕ) : NatTime x (fun _ => m) := constant _ _

theorem inc (h : NatTime x n) : NatTime x (fun i => n i+1) := plus _ _ h (constTime _ 1)

theorem spaceTime (hn : NatTime x n) (hb : NatTime x b) :
    NatTime x (fun i => space (n i) (b i)) :=
  inc (mul _ _ hn (plus _ _ (mul _ _ (constTime _ 2) hb) (constTime _ 2)))

theorem carry {β : Type} {r : β → α} {y : β → Word} {u : α → Word}
    (h : Poly y (fun i => x (r i))) (hu : Poly x u) : Poly y (fun i => u (r i)) :=
  thenRun h (reindex hu r)

end ProjectedCensusFV2WordArray

#print axioms ProjectedCensusFV2WordArray.array
#print axioms ProjectedCensusFV2WordArray.build
#print axioms ProjectedCensusFV2WordArray.get
#print axioms ProjectedCensusFV2WordArray.space
#print axioms ProjectedCensusFV2WordArray.size
#print axioms ProjectedCensusFV2WordArray.arraySize
#print axioms ProjectedCensusFV2WordArray.constTime
#print axioms ProjectedCensusFV2WordArray.inc
#print axioms ProjectedCensusFV2WordArray.spaceTime
#print axioms ProjectedCensusFV2WordArray.carry
