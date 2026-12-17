module
public import Research.Combinatorics.ProjectedCensusFV2UnaryParts

@[expose] public section
namespace ProjectedCensusFV2Halve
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

def half : Bool → Bool → Bool × Cell
  | p,true => (!p,if p then some true else none)
  | _,false => (false,some false)

theorem halves (n : ℕ) :
    scan half (fun _ => none) false (encodeNat n) = encodeNat (n/2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 | 1 => rfl
    | n+2 =>
      rw [show (n+2)/2 = n/2+1 by omega]
      have h (k : ℕ) : encodeNat (k+1) = true :: encodeNat k := by
        rw [encodeNat,List.replicate_succ]; rfl
      rw [h,h,h]
      exact congrArg (List.cons true) (ih n (by omega))

def flag (p b : Bool) : Bool × Cell := (false,if p && b then some true else none)

theorem silent (w : Word) : scan flag (fun _ => none) false w = [] := by
  induction w with
  | nil => rfl
  | cons b w ih => exact ih

def inc (n : ℕ) := if n = 0 then 0 else 1

theorem signal (n : ℕ) :
    scan flag (fun _ => none) true (encodeNat n) = List.replicate (inc n) true := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [encodeNat,List.replicate_succ,List.cons_append]
    exact congrArg (List.cons true) (silent _)

def layout (n a : ℕ) := encodeNat n ++ encodeNat a

theorem transition (n a : α → ℕ) :
    Poly (fun i => layout (n i) (a i)) (fun i => layout (n i/2) (inc (n i)+a i)) := by
  obtain ⟨u,v⟩ := ProjectedCensusFV2UnaryParts.pieces n (fun i => encodeNat (a i))
    (ident (fun i => layout (n i) (a i)))
  have all : ∀ b : Bool, b ∈ [false,true] := by intro b; cases b <;> simp
  have h := thenRun u (applyTime _ (ProjectedCensusFV2Stream.linear half (fun _ => none) false _ all))
  have f := thenRun u (applyTime _ (ProjectedCensusFV2Stream.linear flag (fun _ => none) true _ all))
  simp only [halves] at h
  simp only [signal] at f
  simpa only [layout,encodeNat,List.replicate_add,List.append_assoc] using concat h (concat f v)
end ProjectedCensusFV2Halve

#print axioms ProjectedCensusFV2Halve.half
#print axioms ProjectedCensusFV2Halve.halves
#print axioms ProjectedCensusFV2Halve.flag
#print axioms ProjectedCensusFV2Halve.silent
#print axioms ProjectedCensusFV2Halve.inc
#print axioms ProjectedCensusFV2Halve.signal
#print axioms ProjectedCensusFV2Halve.layout
#print axioms ProjectedCensusFV2Halve.transition
