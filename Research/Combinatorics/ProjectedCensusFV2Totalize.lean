module
public import Research.Combinatorics.ProjectedCensusFV2UnaryMath

public import Research.Combinatorics.ProjectedCensusFV2CapTable
@[expose] public section
namespace ProjectedCensusFV2Totalize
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

open ProjectedCensusFV2UnaryMath (length power mul)
open ProjectedCensusFV2CapTable (capped machine)

theorem budget (p : Bound) : Poly id (fun w : Word => encodeNat (p.coeff*(w.length+2)^p.deg)) :=
  mul (fun _ => p.coeff) (fun w : Word => (w.length+2)^p.deg) (constant _ _)
    (power (fun w : Word => w.length+2)
      (plus (fun w : Word => w.length) (fun _ => 2) (length id) (constant _ _)) _)

theorem cutoff {q k : ℕ} (M : Table q k) (n : α → ℕ) :
    Poly (fun i => encodeNat (n i) ++ x i) (fun i => result M (n i) (x i)) := by
  refine ⟨2*input+2,_,_,machine M,fun i => ?_⟩
  obtain ⟨h,e⟩ := capped M (x i) (n i)
  have le : 2*n i+2 ≤ 2*(encodeNat (n i) ++ x i).length+2 := by simp [encodeNat]
  obtain ⟨ok,out⟩ := stable _ _ _ _ h le
  exact ⟨ok,out.trans e⟩

theorem extend {y : α → Word} (h : Poly x y) :
    ∃ f, Time 1 f ∧ ∀ i, f (x i) = y i := by
  obtain ⟨p,q,k,M,hM⟩ := h
  let n := fun w : Word => p.coeff*(w.length+2)^p.deg
  refine ⟨fun w => result M (n w) w,(total _).mp
    (thenRun (concat (budget p) (ident id)) (cutoff (x := id) M n)),fun i => ?_⟩
  exact (stable _ _ _ _ (hM i).1 (p.valid _)).2.trans (hM i).2

end ProjectedCensusFV2Totalize

#print axioms ProjectedCensusFV2Totalize.budget
#print axioms ProjectedCensusFV2Totalize.cutoff
#print axioms ProjectedCensusFV2Totalize.extend
