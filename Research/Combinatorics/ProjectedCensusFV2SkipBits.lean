module
public import Research.Combinatorics.ProjectedCensusFV2WidthScan

@[expose] public section
namespace ProjectedCensusFV2SkipBits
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

def pass (p b : Bool) : Bool × Cell := (true,if p then some b else none)

theorem pass_eq (w : Word) : scan pass (fun _ => none) true w = w := by
  induction w with
  | nil => rfl
  | cons b w ih => exact congrArg (List.cons b) ih

theorem tail (w : α → Word) : Poly w (fun i => (w i).tail) := by
  have h (y : Word) : scan pass (fun _ => none) false y = y.tail := by
    cases y with
    | nil => rfl
    | cons b y => exact pass_eq y
  simpa only [h] using applyTime w (ProjectedCensusFV2Stream.linear pass (fun _ => none)
    false [false,true] (by intro b; cases b <;> simp))

theorem drop (n : α → ℕ) (w : α → Word)
    (hn : Poly x (fun i => encodeNat (n i))) (hw : Poly x w) :
    Poly x (fun i => (w i).drop (n i)) := by
  have h := bounded n (fun i j => (w i).drop j) input
    (by
      intro i j _
      change _ ≤ (encodeNat (n i) ++ (w i).drop 0).length
      simp; omega)
    (by
      simp only [← List.tail_drop]
      exact tail _)
  simp only [List.drop_zero] at h
  exact thenRun (concat hn hw) h

def ones (_ : Unit) (b : Bool) : Unit × Cell := ((),if b then some true else none)

theorem ones_eq (n : ℕ) : scan ones (fun _ => none) () (encodeNat n) = List.replicate n true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [encodeNat,List.replicate_succ,List.cons_append]
    exact congrArg (List.cons true) ih

theorem plus (n m : α → ℕ) (hn : Poly x (fun i => encodeNat (n i)))
    (hm : Poly x (fun i => encodeNat (m i))) :
    Poly x (fun i => encodeNat (n i + m i)) := by
  have e := thenRun hn (applyTime _ (ProjectedCensusFV2Stream.linear ones (fun _ => none) () [()] (by simp)))
  simp only [ones_eq] at e
  simpa only [encodeNat,List.replicate_add,List.append_assoc] using concat e hm

theorem afterWord (b v : α → ℕ) (w : α → Word)
    (hn : Poly x (fun i => encodeNat (b i)))
    (hw : Poly x (fun i => word (b i) (v i) ++ w i)) : Poly x w := by
  have h (i : α) : (word (b i) (v i) ++ w i).drop (b i) = w i := by
    simpa only [word_length] using List.drop_left (l₁ := word (b i) (v i)) (l₂ := w i)
  simpa only [h] using drop b _ hn hw
end ProjectedCensusFV2SkipBits

#print axioms ProjectedCensusFV2SkipBits.pass
#print axioms ProjectedCensusFV2SkipBits.pass_eq
#print axioms ProjectedCensusFV2SkipBits.tail
#print axioms ProjectedCensusFV2SkipBits.drop
#print axioms ProjectedCensusFV2SkipBits.ones
#print axioms ProjectedCensusFV2SkipBits.ones_eq
#print axioms ProjectedCensusFV2SkipBits.plus
#print axioms ProjectedCensusFV2SkipBits.afterWord
