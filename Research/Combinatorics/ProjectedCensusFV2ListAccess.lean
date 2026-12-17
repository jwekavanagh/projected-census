module
public import Research.Combinatorics.ProjectedCensusFV2ListScan

@[expose] public section
namespace ProjectedCensusFV2ListAccess
open ProjectedCensusFV2Triple ProjectedCensusFV2WireCodec ProjectedCensusFV2Time
open ProjectedCensusFV2Transducer
open ProjectedCensusFV2Envelope (Bound num input entry)
open ProjectedCensusFV2PolyLoop
open ProjectedCensusFV8C (encodeNat)
open ProjectedCensusFV8F (msbValue)
open ProjectedCensusFV2Stream (scan)
open ProjectedCensusFV2PairPoly
open ProjectedCensusFV8G (word word_length word_value)
variable {α : Type} {x : α → Word}
open ProjectedCensusFV2UnaryParts (pieces)
open ProjectedCensusFV2SkipBits (plus)
open ProjectedCensusFV2Envelope (serialize reply_count)
open ProjectedCensusFV2RangeLoop (Index params row generate)
open ProjectedCensusFV2UnaryMath (params_spec)

open ProjectedCensusFV2ListScan

theorem step (l : α → List Word) (h : ∀ i, l i ≠ []) :
    Poly (fun i => serialize (l i)) (fun i => serialize (l i).tail) := by
  let s := fun i => (l i).head (h i)
  have e (i : α) : serialize (l i) = true::(entry (s i) ++ serialize (l i).tail) := by
    conv_lhs => rw [← List.cons_head_tail (h i)]
    rfl
  simp only [e]
  exact thenRun (ProjectedCensusFV2SkipBits.tail _) (second s _)

theorem suffix_bound (l : List Word) (j : ℕ) :
    (serialize (l.drop j)).length ≤ (serialize l).length := by
  induction l generalizing j with
  | nil => simp
  | cons w l ih =>
    cases j with
    | zero => simp
    | succ j =>
      rw [List.drop_succ_cons,serialize,List.length_cons,List.length_append]
      have := ih j
      omega

theorem suffix (l : α → List Word) (n : α → ℕ) (le : ∀ i, n i ≤ (l i).length) :
    Poly (fun i => encodeNat (n i) ++ serialize (l i)) (fun i => serialize ((l i).drop (n i))) := by
  have u := bounded n (fun i j => serialize ((l i).drop j)) input
    (by
      intro i j _
      change _ ≤ (encodeNat (n i) ++ serialize ((l i).drop 0)).length
      rw [List.drop_zero,List.length_append]
      exact (suffix_bound _ _).trans (Nat.le_add_left _ _))
    (by
      simp only [← List.tail_drop]
      apply step
      intro a
      have := le a.val.1
      have p := a.property
      intro eq
      have z := congrArg List.length eq
      simp only [List.length_drop,List.length_nil] at z
      omega)
  simpa only [List.drop_zero] using u

theorem get (l : α → List Word) (n : α → ℕ) (lt : ∀ i, n i < (l i).length) :
    Poly (fun i => encodeNat (n i) ++ serialize (l i)) (fun i => (l i)[n i]'(lt i)) := by
  have e := suffix l n (fun i => (lt i).le)
  have a (i : α) : serialize ((l i).drop (n i)) =
      true::(entry ((l i)[n i]'(lt i)) ++ serialize ((l i).drop (n i+1))) := by
    rw [List.drop_eq_getElem_cons (lt i),serialize]
  simp only [a] at e
  exact thenRun (thenRun e (ProjectedCensusFV2SkipBits.tail _))
    (first (fun i => (l i)[n i]'(lt i)) (fun i => serialize ((l i).drop (n i+1))))

end ProjectedCensusFV2ListAccess

#print axioms ProjectedCensusFV2ListAccess.step
#print axioms ProjectedCensusFV2ListAccess.suffix_bound
#print axioms ProjectedCensusFV2ListAccess.suffix
#print axioms ProjectedCensusFV2ListAccess.get
