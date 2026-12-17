module
public import Research.Combinatorics.ProjectedCensusFV2BalancedUse

@[expose] public section
namespace ProjectedCensusFV2BalancedConstruction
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
open ProjectedCensusFV2BalancedUse (family projectBy applyAt)

def output (m n : ℕ) := serialize ((family m n).map
  (fun A => entry (wire A) ++ wire (inverseMatrix (gaussPlan A))))

theorem specification (m n : ℕ) (hm : 1 < m) (hn : n ≤ m) (hp : width m ≤ n) :
    (family m n).length = count m ∧
    (∀ A ∈ family m n,
      let inv := matVec (inverseMatrix (gaussPlan A))
      Function.LeftInverse inv (matVec A) ∧ Function.RightInverse inv (matVec A) ∧
      Function.Surjective (projectBy A (width m) hp) ∧
      ∀ x y, projectBy A (width m) hp (ProjectedCensusFV2Gauss.plus x y) =
        ProjectedCensusFV2Gauss.plus (projectBy A (width m) hp x) (projectBy A (width m) hp y)) ∧
    ∀ S : Finset (Vec n), scale m ^ 4 ≤ S.card →
      ∃ A ∈ family m n, scale m ^ 3 ≤ (S.image (projectBy A (width m) hp)).card := by
  obtain ⟨len,good,spread⟩ := ProjectedCensusFV2Uniform.completed m hm n hn hp
  simp only [family,matrices,hp,dite_true,List.length_map,List.mem_map]
  refine ⟨len,?_,?_⟩
  · rintro _ ⟨r,hr,rfl⟩
    exact good r hr
  · intro S large
    obtain ⟨r,hr,e⟩ := spread S large
    exact ⟨_,⟨r,hr,rfl⟩,e⟩

/-- Uniform construction and use of the ordered family in Lemma 3.1.
The same machines work for all admissible dimensions and table indices. -/
theorem uniform (hm : NatTime x m) (hn : NatTime x n)
    (large : ∀ i, 1 < m i) (bound : ∀ i, n i ≤ m i) (le : ∀ i, width (m i) ≤ n i) :
    Poly x (fun i => output (m i) (n i)) ∧
    ∀ (j : α → ℕ) (u : (i : α) → Vec (n i)), NatTime x j → VT x u →
      ∀ lt : ∀ i, j i < count (m i),
        let A := fun i => (family (m i) (n i))[j i]'(by
          rw [(specification _ _ (large i) (bound i) (le i)).1]; exact lt i)
        VT x (fun i => matVec (A i) (u i)) ∧
        VT x (fun i => projectBy (A i) (width (m i)) (le i) (u i)) ∧
        VT x (fun i => matVec (inverseMatrix (gaussPlan (A i))) (u i)) := by
  refine ⟨paired hm hn le,?_⟩
  intro j u hj hu lt
  exact applyAt hm hn le hj (fun i => by
    rw [(specification _ _ (large i) (bound i) (le i)).1]; exact lt i) hu

end ProjectedCensusFV2BalancedConstruction

#print axioms ProjectedCensusFV2BalancedConstruction.output
#print axioms ProjectedCensusFV2BalancedConstruction.specification
#print axioms ProjectedCensusFV2BalancedConstruction.uniform
