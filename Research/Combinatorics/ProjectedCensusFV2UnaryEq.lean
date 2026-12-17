module
public import Research.Combinatorics.ProjectedCensusFV2Totalize

public import Research.Combinatorics.ProjectedCensusFV2Dispatch
@[expose] public section
namespace ProjectedCensusFV2UnaryEq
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

def empty : Word → Word :=
  scan (fun (_ : Bool) _ => (false,none)) (fun p => some p) true

theorem empty_spec (w : Word) : empty w = [decide (w = [])] := by
  have h (z : Word) : scan (fun (_ : Bool) _ => (false,none)) (fun p => some p) false z = [false] := by
    induction z with
    | nil => rfl
    | cons a z ih => exact ih
  cases w with
  | nil => rfl
  | cons b w => exact h w

theorem diff (n m : α → ℕ) (hn : Poly x (fun i => encodeNat (n i)))
    (hm : Poly x (fun i => encodeNat (m i))) :
    Poly x (fun i => List.replicate (n i - m i) true) := by
  have u := thenRun hn (applyTime _ (ProjectedCensusFV2Stream.linear
    ProjectedCensusFV2SkipBits.ones (fun _ => none) () [()] (by simp)))
  simp only [ProjectedCensusFV2SkipBits.ones_eq] at u
  simpa only [List.drop_replicate] using ProjectedCensusFV2SkipBits.drop m _ hm u

theorem equal (n m : α → ℕ) (hn : Poly x (fun i => encodeNat (n i)))
    (hm : Poly x (fun i => encodeNat (m i))) :
    Poly x (fun i => [decide (n i = m i)]) := by
  have t : Time 1 empty :=
    ProjectedCensusFV2Stream.linear _ _ _ [true,false] (by intro b; cases b <;> simp)
  have e (a b : ℕ) : (List.replicate (a-b) true ++ List.replicate (b-a) true = []) ↔ a = b := by
    rw [← List.length_eq_zero_iff,List.length_append,List.length_replicate,List.length_replicate]
    omega
  simpa only [empty_spec,e] using thenRun (concat (diff n m hn hm) (diff m n hm hn)) (applyTime _ t)

theorem branch (b : α → Bool) (hb : Poly x (fun i => [b i])) (y : α → Word)
    (pos : Poly (fun i : {a // b a = true} => x i.val) (fun i => y i.val))
    (neg : Poly (fun i : {a // b a = false} => x i.val) (fun i => y i.val)) :
    Poly x y := by
  refine thenRun (concat hb (ident x)) (ProjectedCensusFV2Dispatch.casesOnTag pos neg _ _ ?_)
  intro i
  cases h : b i with
  | true => exact Or.inl ⟨⟨i,h⟩,rfl,rfl⟩
  | false => exact Or.inr ⟨⟨i,h⟩,rfl,rfl⟩

end ProjectedCensusFV2UnaryEq

#print axioms ProjectedCensusFV2UnaryEq.empty
#print axioms ProjectedCensusFV2UnaryEq.empty_spec
#print axioms ProjectedCensusFV2UnaryEq.diff
#print axioms ProjectedCensusFV2UnaryEq.equal
#print axioms ProjectedCensusFV2UnaryEq.branch
