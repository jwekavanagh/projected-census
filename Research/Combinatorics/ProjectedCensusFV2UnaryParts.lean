module
public import Research.Combinatorics.ProjectedCensusFV2PairPoly

public import Research.Combinatorics.ProjectedCensusFV2Address
@[expose] public section
namespace ProjectedCensusFV2UnaryParts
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

def splitAt (front : Bool) (live b : Bool) : Bool × Cell :=
  (live && b,if live = front then some b else none)

def part (front : Bool) := scan (splitAt front) (fun _ => none)

theorem dead (front : Bool) (y : Word) :
    part front false y = if front then [] else y := by
  induction y with
  | nil => cases front <;> rfl
  | cons b y ih =>
    unfold part at *
    cases front <;> simp [scan,splitAt,push,ih] at *

theorem cut (front : Bool) (n : ℕ) (y : Word) :
    part front true (encodeNat n ++ y) = if front then encodeNat n else y := by
  induction n with
  | zero => cases front <;> simp [encodeNat,part,scan,splitAt,push,show
      ∀ f, scan (splitAt f) (fun _ => none) false y = if f then [] else y from fun f => dead f y]
  | succ n ih =>
    rw [show encodeNat (n+1) = true :: encodeNat n by rw [encodeNat,List.replicate_succ]; rfl]
    unfold part at *
    cases front <;> simp [scan,splitAt,push,ih] at *

theorem pieces (n : α → ℕ) (y : α → Word)
    (h : Poly x (fun i => encodeNat (n i) ++ y i)) :
    Poly x (fun i => encodeNat (n i)) ∧ Poly x y := by
  have e (f : Bool) := thenRun h (applyTime _ (ProjectedCensusFV2Stream.linear
    (splitAt f) (fun _ => none) true [false,true] (by intro b; cases b <;> simp)))
  change ∀ f, Poly x (fun i => part f true (encodeNat (n i) ++ y i)) at e
  exact ⟨by simpa only [cut,ite_true] using e true,by simpa [cut] using e false⟩

theorem wire (b v : α → ℕ) (y : α → Word)
    (width : Poly x (fun i => encodeNat (b i)))
    (payload : Poly x (fun i => word (b i) (v i) ++ y i))
    (fit : ∀ i, v i < 2^(b i)) (le : ∀ i, v i ≤ (x i).length) :
    Poly x (fun i => encodeNat (v i)) := by
  have h := ProjectedCensusFV2Address.unary (fun i => word (b i) (v i)) (fun i => y i ++ x i)
    (by intro i; rw [word_value _ _ (fit i),List.length_append]; have := le i; omega)
  simp only [word_length,word_value _ _ (fit _)] at h
  have t := concat width (concat payload (ident x))
  simp only [List.append_assoc] at t
  exact (pieces v (fun i => y i ++ x i) (thenRun t h)).1
end ProjectedCensusFV2UnaryParts

#print axioms ProjectedCensusFV2UnaryParts.splitAt
#print axioms ProjectedCensusFV2UnaryParts.part
#print axioms ProjectedCensusFV2UnaryParts.dead
#print axioms ProjectedCensusFV2UnaryParts.cut
#print axioms ProjectedCensusFV2UnaryParts.pieces
#print axioms ProjectedCensusFV2UnaryParts.wire
