module
public import Research.Combinatorics.ProjectedCensusFV2NodeTime

@[expose] public section
namespace ProjectedCensusFV2LayerRootTime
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

def tape {D : Dim} (k b : ℕ) (l : List (Node (F D))) := serialize (l.map (node k b))

theorem process (hl : Poly x (fun i => tape (k i) (b i) (l i)))
    (vl : ∀ i, ∀ q ∈ l i, valid (k i) (b i) q)
    (f : (i : α) → Node (F (D i)) → List Word)
    (t : ∀ {β : Type} (r : β → α) {y : β → Word} (q : (i : β) → Node (F (D (r i)))),
      Poly y (fun i => x (r i)) → Poly y (fun i => node (k (r i)) (b (r i)) (q i)) →
      (∀ i, valid (k (r i)) (b (r i)) (q i)) → Poly y (fun i => serialize (f (r i) (q i)))) :
    Poly x (fun i => serialize ((l i).flatMap (f i))) := by
  let β := fun i => {q // q ∈ l i}
  let enc := fun i (q : β i) => node (k i) (b i) q.val
  have h : Poly x (fun i => serialize ((l i).attach.map (enc i))) := by
    have e (i : α) : (l i).attach.map (enc i) = (l i).map (node (k i) (b i)) := List.attach_map_val
    simp only [e]
    exact hl
  have eq (i : α) : (l i).attach.flatMap (fun q => f i q.val) = (l i).flatMap (f i) := by
    simp only [List.flatMap_def]
    exact congrArg List.flatten (show (l i).attach.map (fun q => f i q.val) = (l i).map (f i)
      from List.attach_map_val)
  simp only [← eq]
  apply ProjectedCensusFV2EncodedLoop.expand (β := β) (fun i => (l i).attach) enc
    (fun i q => f i q.val) h
  let a := fun q : Σ i, β i => x q.1
  let z := fun q : Σ i, β i => enc q.1 q.2
  exact t Sigma.fst (fun q => q.2.val) (first a z) (second a z)
    (fun q => vl _ _ q.2.property)

theorem advance (h : Ready x D) (hk : NatTime x k) (hb : NatTime x b)
    (hl : Poly x (fun i => tape (k i) (b i) (l i))) (vl : ∀ i, ∀ q ∈ l i, valid (k i) (b i) q) :
    Poly x (fun i => tape (k i) (b i+k i) ((l i).flatMap (children (k i) (b i)))) := by
  simp only [tape,List.map_flatMap]
  apply process hl vl
  intro β r y q hy hq v
  have g := fun u => side (move h r hy) (thenRun hy (reindex hk r)) (thenRun hy (reindex hb r))
    (q := q) hq v u
  simp only [children,List.map_append]
  exact ProjectedCensusFV2NodeTime.append (g false) (g true)

theorem collect (h : Ready x D) (hk : NatTime x k) (hb : NatTime x b)
    (hl : Poly x (fun i => tape (k i) (b i) (l i))) (vl : ∀ i, ∀ q ∈ l i, valid (k i) (b i) q) :
    Poly x (fun i => serialize ((l i).flatMap (finish (b i)))) := by
  apply process hl vl
  intro β r y q hy hq v
  exact done (move h r hy) (thenRun hy (reindex hk r)) (thenRun hy (reindex hb r)) (q := q) hq v

end ProjectedCensusFV2LayerRootTime

#print axioms ProjectedCensusFV2LayerRootTime.tape
#print axioms ProjectedCensusFV2LayerRootTime.process
#print axioms ProjectedCensusFV2LayerRootTime.advance
#print axioms ProjectedCensusFV2LayerRootTime.collect
