module
public import Research.Combinatorics.ProjectedCensusFV2PolyLoop
public import Research.Combinatorics.ProjectedCensusFV2Triple

@[expose] public section
namespace ProjectedCensusFV2AddrStep
open ProjectedCensusFV2Triple ProjectedCensusFV2WireCodec ProjectedCensusFV2Time
open ProjectedCensusFV2Transducer
open ProjectedCensusFV2Envelope (Bound num input)
open ProjectedCensusFV2PolyLoop
open ProjectedCensusFV8C (encodeNat)
open ProjectedCensusFV8F (msbValue)

def prog : Code (Fin 5)
  | 0,some true,_,_ => some (1,.pop,.stay,.stay,some true)
  | 1,_,_,_ => some (0,.stay,.stay,.stay,some true)
  | 0,some false,_,_ => some (2,.pop,.stay,.stay,none)
  | 2,some b,_,_ => some (3,.pop,.stay,.stay,if b then some true else none)
  | 3,_,_,_ => some (4,.stay,.stay,.stay,some false)
  | 4,some b,_,_ => some (4,.pop,.stay,.stay,some b)
  | _,_,_,_ => none

def next (n : ℕ) (b : Bool) := 2*n + if b then 1 else 0

theorem copy (x v : Word) :
    Steps prog x.length ⟨4,x,[],[],v⟩ ⟨4,[],[],[],x.reverse ++ v⟩ := by
  induction x generalizing v with
  | nil => exact ⟨0,le_rfl,rfl⟩
  | cons b x ih =>
    rw [List.length_cons,Nat.add_comm,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact join _ (one _ rfl) (ih (b::v))

theorem path (n : ℕ) (b : Bool) (x v : Word) :
    Steps prog (2*n+3) ⟨0,encodeNat n ++ b::x,[],[],v⟩
      ⟨4,x,[],[],(encodeNat (next n b)).reverse ++ v⟩ := by
  induction n generalizing v with
  | zero => cases b <;> exact ⟨3,le_rfl,rfl⟩
  | succ n ih =>
    have e : Steps prog 2 ⟨0,encodeNat (n+1) ++ b::x,[],[],v⟩
        ⟨0,encodeNat n ++ b::x,[],[],true::true::v⟩ := by
      rw [encodeNat,List.replicate_succ]
      exact ⟨2,le_rfl,rfl⟩
    have a : next (n+1) b = next n b + 1 + 1 := by unfold next; omega
    rw [a,show 2*(n+1)+3 = 2+(2*n+3) by omega]
    simpa only [encodeNat,List.replicate_succ,List.cons_append,List.reverse_cons,
      List.append_assoc,List.nil_append] using join _ e (ih (true::true::v))

theorem stepPoly {α : Type} (n : α → ℕ) (b : α → Bool) (x : α → Word) :
    Poly (fun i => encodeNat (n i) ++ b i :: x i)
      (fun i => encodeNat (next (n i) (b i)) ++ x i) := by
  have all (j : Fin 5) : j ∈ [0,1,2,3,4] := by fin_cases j <;> decide
  refine ⟨2*input,_,_,ProjectedCensusFV2Triple.compile prog 0 [1,2,3,4],fun i => ?_⟩
  have u := join _ (path (n i) (b i) (x i) []) (copy (x i) _)
  obtain ⟨ok,e⟩ := finish prog 0 [1,2,3,4] all _ _ _ u rfl
  have le : 2*n i+3+(x i).length ≤ 2*(encodeNat (n i) ++ b i :: x i).length := by
    simp [encodeNat]; omega
  obtain ⟨stop,out⟩ := stable _ _ _ _ ok le
  exact ⟨stop,out.trans (by simpa using e)⟩
end ProjectedCensusFV2AddrStep

#print axioms ProjectedCensusFV2AddrStep.prog
#print axioms ProjectedCensusFV2AddrStep.next
#print axioms ProjectedCensusFV2AddrStep.copy
#print axioms ProjectedCensusFV2AddrStep.path
#print axioms ProjectedCensusFV2AddrStep.stepPoly
