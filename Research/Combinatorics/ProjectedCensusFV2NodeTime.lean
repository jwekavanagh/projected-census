module
public import Research.Combinatorics.ProjectedCensusFV2Frontier

@[expose] public section
namespace ProjectedCensusFV2NodeTime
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

def node {D : Dim} (k b : ℕ) (q : Node (F D)) := entry q.1 ++ dense k b q.2

def valid {D : Dim} (k b : ℕ) (q : Node (F D)) :=
  ProjectedCensusFV2RootTable.pack k b q.2 = q.2

theorem single {u : α → Word} (hu : Poly x u) : Poly x (fun i => serialize [u i]) :=
  concat (constant x [true]) (concat (thenRun hu (escape u)) (constant x [false]))

theorem append {s t : α → List Word} (hs : Poly x (fun i => serialize (s i)))
    (ht : Poly x (fun i => serialize (t i))) : Poly x (fun i => serialize (s i ++ t i)) := by
  refine agree (concat (strip _ hs) ht) ?_
  intro i
  simp [ProjectedCensusFV2ListScan.codec,data]

theorem side (h : Ready x D) (hk : NatTime x k) (hb : NatTime x b)
    (hq : Poly x (fun i => node (k i) (b i) (q i))) (v : ∀ i, valid (k i) (b i) (q i)) (u : Bool) :
    Poly x (fun i => serialize ((descend (k i) (b i) (q i) u).map (node (k i) (b i+k i)))) := by
  let a := fun i => (q i).1
  let z := fun i => dense (k i) (b i) (q i).2
  have g : DT x k b (fun i => (q i).2) := ⟨thenRun hq (second a z),v⟩
  have t := ProjectedCensusFV2ChildTime.check h hk hb g u
  have c : FT (D := D) x (fun i => ProjectedCensusFV2RootSearch.digit (F (D i)) u) := by
    cases u
    · exact zero h
    · exact one h
  have y := ProjectedCensusFV2ChildTime.time h hk hb g c
  have p := single (pair (concat (thenRun hq (first a z)) (constant _ [u])) y.1)
  refine agree (conditional t p (constant _ (serialize []))) ?_
  intro i
  simp only [descend,decide_eq_true_eq]
  split <;> rfl

theorem done (h : Ready x D) (hk : NatTime x k) (hb : NatTime x b)
    (hq : Poly x (fun i => node (k i) (b i) (q i))) (v : ∀ i, valid (k i) (b i) (q i)) :
    Poly x (fun i => serialize (finish (b i) (q i))) := by
  let a := fun i => (q i).1
  let z := fun i => dense (k i) (b i) (q i).2
  have g : DT x k b (fun i => (q i).2) := ⟨thenRun hq (second a z),v⟩
  refine agree (conditional (ProjectedCensusFV2ChildTime.stop h hk hb g)
    (single (thenRun hq (first a z))) (constant _ (serialize []))) ?_
  intro i
  unfold ProjectedCensusFV2Frontier.finish
  split <;> rfl

end ProjectedCensusFV2NodeTime

#print axioms ProjectedCensusFV2NodeTime.node
#print axioms ProjectedCensusFV2NodeTime.valid
#print axioms ProjectedCensusFV2NodeTime.single
#print axioms ProjectedCensusFV2NodeTime.append
#print axioms ProjectedCensusFV2NodeTime.side
#print axioms ProjectedCensusFV2NodeTime.done
