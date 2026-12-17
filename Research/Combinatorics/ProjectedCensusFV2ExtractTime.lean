module
public import Research.Combinatorics.ProjectedCensusFV2RootBound

@[expose] public section
namespace ProjectedCensusFV2ExtractTime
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

open ProjectedCensusFV2RootBound (layer budget invariant)
variable {P : (i : α) → Bi (F (D i))}

theorem time (h : Ready x D) (hk : NatTime x k) (hb : NatTime x b) (hd : NatTime x d)
    (ha : DT x k b A) (hm : ∀ i, Models (k i) (b i) (A i) (P i)) (ne : ∀ i, P i ≠ 0) :
    Poly x (fun i => serialize (extract (k i) (b i) (d i) (A i)).1) := by
  let w := fun i j => b i+j*k i
  let s := fun i j => tape (k i) (w i j) (layer (k i) (b i) j (A i))
  have init : Poly x (fun i => s i 0) := by
    have z := ProjectedCensusFV2ChildTime.normalized h hk hb ha
    simp only [s,w,layer,front,Nat.zero_mul,Nat.add_zero,tape,List.map_cons,List.map_nil,node]
    exact single (pair (constant _ []) z.1)
  have hw := plus _ _ hb (mul _ _ hd hk)
  have pad : NatTime x (fun i => budget (k i) (b i) (d i) (D i).val) :=
    spaceTime (inc (mul _ _ hd hk)) (plus _ _ (inc (mul _ _ (constTime _ 2) hd))
      (spaceTime (inc hk) (spaceTime (inc hw) h.1)))
  have a : Poly x (fun i => s i (d i)) := by
    apply iterate d s _ hd init pad
    · intro i j le
      exact (ProjectedCensusFV2RootBound.size (hm i) (ne i) j _ le).trans (by simp [encodeNat])
    let r := fun i : Index d => i.val.1
    have ctx := context (s := s) (n := d) (ident x)
    have u := fields x d s
    have hh := context (s := s) (n := d) hk
    have t := advance (move h r ctx) hh (plus _ _ (context hb) (mul _ _ u.1 hh))
      (l := fun i => layer (k (r i)) (b (r i)) i.val.2 (A (r i))) u.2
      (fun _ _ hq => (invariant _ _ _ _ _ hq).1)
    refine agree t ?_
    intro i
    simp only [s,w,layer,r,ProjectedCensusFV2Frontier.step,Nat.succ_mul,Nat.add_assoc]
  refine agree (collect h hk hw (l := fun i => layer (k i) (b i) (d i) (A i)) a
    (fun _ _ hq => (invariant _ _ _ _ _ hq).1)) ?_
  intro i
  simp [layer,ProjectedCensusFV2Frontier.output,extract]

end ProjectedCensusFV2ExtractTime

#print axioms ProjectedCensusFV2ExtractTime.time
