module
public import Research.Combinatorics.ProjectedCensusFV2WordOps

@[expose] public section
namespace ProjectedCensusFV2WordTest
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

def prog : Code (Fin 5)
  | 0,some true,_,_ => some (1,.pop,.stay,.stay,none)
  | 0,some false,_,_ => some (2,.pop,.stay,.stay,none)
  | 1,some b,_,_ => some (0,.pop,.put b,.stay,none)
  | 2,_,some b,_ => some (2,.stay,.pop,.put b,none)
  | 2,_,none,_ => some (3,.stay,.stay,.stay,none)
  | 3,some a,_,some b =>
    if a = b then some (3,.pop,.stay,.pop,none) else some (4,.stay,.stay,.stay,some false)
  | 3,none,_,none => some (4,.stay,.stay,.stay,some true)
  | 3,_,_,_ => some (4,.stay,.stay,.stay,some false)
  | _,_,_,_ => none

theorem check (x y : Word) :
    ∃ a b, Steps prog (x.length+1) ⟨3,y,[],x,[]⟩ ⟨4,a,[],b,[decide (x = y)]⟩ := by
  induction x generalizing y with
  | nil =>
    cases y <;> exact ⟨_,_,1,by omega,rfl⟩
  | cons b x ih =>
    cases y with
    | nil => exact ⟨_,_,1,by omega,rfl⟩
    | cons c y =>
      by_cases h : c = b
      · subst c
        obtain ⟨u,v,e⟩ := ih y
        simp only [List.cons.injEq,true_and,List.length_cons,Nat.add_comm (x.length+1) 1]
        exact ⟨u,v,join _ (one _ (by simp [step,prog,ProjectedCensusFV2Triple.modify,push])) e⟩
      · cases c <;> cases b <;> first | contradiction | exact ⟨_,_,1,by omega,rfl⟩

theorem load (x y z : Word) :
    Steps prog (2*x.length+1) ⟨0,entry x ++ y,z,[],[]⟩
      ⟨2,y,x.reverse ++ z,[],[]⟩ := by
  induction x generalizing z with
  | nil => exact one _ rfl
  | cons b x ih =>
    have e : Steps prog 2 ⟨0,entry (b::x) ++ y,z,[],[]⟩
        ⟨0,entry x ++ y,b::z,[],[]⟩ := ⟨2,le_rfl,rfl⟩
    simpa [show 2*(x.length+1)+1 = 2+(2*x.length+1) by omega] using join _ e (ih (b::z))

theorem transfer (x y z : Word) :
    Steps prog (x.length+1) ⟨2,y,x,z,[]⟩ ⟨3,y,[],x.reverse ++ z,[]⟩ := by
  induction x generalizing z with
  | nil => exact one _ rfl
  | cons b x ih =>
    rw [List.length_cons,Nat.add_comm (x.length+1),List.reverse_cons,List.append_assoc,List.singleton_append]
    exact join _ (one _ rfl) (ih (b::z))

theorem eq (x y : α → Word) :
    Poly (fun i => entry (x i) ++ y i) (fun i => [decide (x i = y i)]) := by
  have all (i : Fin 5) : i ∈ [0,1,2,3,4] := by fin_cases i <;> decide
  refine ⟨4*input+3,_,_,ProjectedCensusFV2Triple.compile prog 0 [1,2,3,4],fun i => ?_⟩
  have a := join _ (load (x i) (y i) []) (transfer _ _ [])
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse] at a
  obtain ⟨u,v,t⟩ := check (x i) (y i)
  obtain ⟨ok,r⟩ := finish prog 0 [1,2,3,4] all _ _ _ (join _ a t) rfl
  have le : 2*(x i).length+1+((x i).length+1)+((x i).length+1) ≤
      4*(entry (x i) ++ y i).length+3 := by
    have len (w : Word) : w.length ≤ (entry w).length := by
      induction w <;> simp [entry]; omega
    rw [List.length_append]; have := len (x i); omega
  obtain ⟨stop,out⟩ := stable _ _ _ _ ok le
  exact ⟨stop,out.trans r⟩

end ProjectedCensusFV2WordTest

#print axioms ProjectedCensusFV2WordTest.prog
#print axioms ProjectedCensusFV2WordTest.check
#print axioms ProjectedCensusFV2WordTest.load
#print axioms ProjectedCensusFV2WordTest.transfer
#print axioms ProjectedCensusFV2WordTest.eq
