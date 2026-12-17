module
public import Research.Combinatorics.ProjectedCensusFV2BranchTable

@[expose] public section
namespace ProjectedCensusFV2Dispatch
open ProjectedCensusFV2Transducer ProjectedCensusFV2Splice ProjectedCensusFV2WireCodec
open ProjectedCensusFV2PolyLoop
variable {q k Q K : ℕ}

open ProjectedCensusFV2Envelope (Bound num input)
open ProjectedCensusFV2BranchTable
open ProjectedCensusFV2LiftTable

theorem casesOnTag {α β γ : Type} {x y : α → Word} {u v : β → Word}
    (h : Poly x y) (g : Poly u v) (src dst : γ → Word)
    (cases : ∀ i, (∃ j, src i = true :: x j ∧ dst i = y j) ∨
      (∃ j, src i = false :: u j ∧ dst i = v j)) :
    Poly src dst := by
  obtain ⟨p,q,k,M,hM⟩ := h
  obtain ⟨a,r,l,N,hN⟩ := g
  let b (p : Bound) := num p.coeff*(input+2)^p.deg
  have cost (p : Bound) (w : Word) (c : Bool) : p.val w.length ≤ (b p).val (c::w).length :=
    (p.valid _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.add_le_add_right (Nat.le_succ _) _) _))
  refine ⟨b p+b a+1,_,_,branch M N,fun i => ?_⟩
  rcases cases i with ⟨j,s,t⟩|⟨j,s,t⟩
  · rw [s,t]
    obtain ⟨ok,e⟩ := hM j
    exact And.imp_right (fun z => z.trans e) (execute M _ _ _ (pos M N) _ _ _ _
      (enter_yes M N _) ok (Nat.succ_le_succ ((cost p _ true).trans (Nat.le_add_right _ _))))
  · rw [s,t]
    obtain ⟨ok,e⟩ := hN j
    exact And.imp_right (fun z => z.trans e) (execute N _ _ _ (neg M N) _ _ _ _
      (enter_no M N _) ok (Nat.succ_le_succ ((cost a _ false).trans (Nat.le_add_left _ _))))
end ProjectedCensusFV2Dispatch

#print axioms ProjectedCensusFV2Dispatch.casesOnTag
