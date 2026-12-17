module
public import Research.Combinatorics.ProjectedCensusFV2ListEmit

@[expose] public section
namespace ProjectedCensusFV2WordOps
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
open ProjectedCensusFV2ListScan (pack strip data emit)
open ProjectedCensusFV2ListEmit (each loop mapWords mapBits)
open ProjectedCensusFV2UnaryEq (branch)

def both (x : α → Word) (a : α × Word) := entry (x a.1) ++ a.2
theorem environment {z : α → Word} (h : Poly x z) : Poly (both x) (fun a => z a.1) :=
  thenRun (first (fun a : α × Word => x a.1) Prod.snd) (reindex h Prod.fst)

theorem element (x : α → Word) : Poly (both x) Prod.snd :=
  second (fun a : α × Word => x a.1) Prod.snd

theorem conditional {b : α → Bool} {u v : α → Word} (hb : Poly x (fun i => [b i]))
    (hu : Poly x u) (hv : Poly x v) :
    Poly x (fun i => if b i then u i else v i) := by
  apply branch b hb
  · simp only [show ∀ i : {a // b a = true}, b i.val = true from fun i => i.property,ite_true]
    exact reindex hu Subtype.val
  · simp only [show ∀ i : {a // b a = false}, b i.val = false from fun i => i.property,
      Bool.false_eq_true,ite_false]
    exact reindex hv Subtype.val

theorem negate {b : α → Bool} (h : Poly x (fun i => [b i])) : Poly x (fun i => [!b i]) :=
  thenRun h (applyTime _ (ProjectedCensusFV2Stream.linear
    (fun (_ : Unit) a => ((),some (!a))) (fun _ => none) () [()] (by simp)))

theorem below {n m : α → ℕ} (hn : Poly x (fun i => encodeNat (n i)))
    (hm : Poly x (fun i => encodeNat (m i))) :
    Poly x (fun i => [decide (n i ≤ m i)]) := by
  have t : Time 1 ProjectedCensusFV2UnaryEq.empty :=
    ProjectedCensusFV2Stream.linear _ _ _ [true,false] (by intro b; cases b <;> simp)
  have e (a b : ℕ) : List.replicate (a-b) true = [] ↔ a ≤ b := by
    rw [← List.length_eq_zero_iff,List.length_replicate]; omega
  simpa only [ProjectedCensusFV2UnaryEq.empty_spec,e] using
    thenRun (ProjectedCensusFV2UnaryEq.diff n m hn hm) (applyTime _ t)

theorem filtered (l : α → List Word) (p : α → Word → Bool)
    (h : Poly x (fun i => serialize (l i))) (hp : each x (fun i w => [p i w])) :
    Poly x (fun i => serialize ((l i).filter (p i))) := by
  have e (i : α) : data ((l i).filter (p i)) =
      (l i).flatMap (fun w => if p i w then emit w else []) := by
    unfold data
    induction l i with
    | nil => rfl
    | cons b l ih => cases v : p i b <;> simp [v,ih]
  apply pack
  simp only [e]
  apply loop _ _ h
  exact conditional (b := fun a : α × Word => p a.1 a.2) hp
    (concat (constant (both x) [true]) (thenRun (element x) (escape _))) (constant _ [])

end ProjectedCensusFV2WordOps

#print axioms ProjectedCensusFV2WordOps.both
#print axioms ProjectedCensusFV2WordOps.environment
#print axioms ProjectedCensusFV2WordOps.element
#print axioms ProjectedCensusFV2WordOps.conditional
#print axioms ProjectedCensusFV2WordOps.negate
#print axioms ProjectedCensusFV2WordOps.below
#print axioms ProjectedCensusFV2WordOps.filtered
