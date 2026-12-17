module
public import Research.Combinatorics.ProjectedCensusFV2AddrStep

@[expose] public section
namespace ProjectedCensusFV2AddrInit
open ProjectedCensusFV2Triple ProjectedCensusFV2WireCodec ProjectedCensusFV2Time
open ProjectedCensusFV2Transducer
open ProjectedCensusFV2Envelope (Bound num input)
open ProjectedCensusFV2PolyLoop
open ProjectedCensusFV8C (encodeNat)
open ProjectedCensusFV8F (msbValue)

def prep : Code (Fin 3)
  | 0,some true,_,_ => some (0,.pop,.stay,.stay,some true)
  | 0,some false,_,_ => some (1,.pop,.stay,.stay,some false)
  | 1,_,_,_ => some (2,.stay,.stay,.stay,some false)
  | 2,some b,_,_ => some (2,.pop,.stay,.stay,some b)
  | _,_,_,_ => none

theorem copy (x v : Word) :
    Steps prep x.length ⟨2,x,[],[],v⟩ ⟨2,[],[],[],x.reverse ++ v⟩ := by
  induction x generalizing v with
  | nil => exact ⟨0,le_rfl,rfl⟩
  | cons b x ih =>
    rw [List.length_cons,Nat.add_comm,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact join _ (one _ rfl) (ih (b::v))

theorem path (n : ℕ) (x v : Word) :
    Steps prep (n+2) ⟨0,encodeNat n ++ x,[],[],v⟩
      ⟨2,x,[],[],false::((encodeNat n).reverse ++ v)⟩ := by
  induction n generalizing v with
  | zero => exact ⟨2,le_rfl,rfl⟩
  | succ n ih =>
    have e : Steps prep 1 ⟨0,encodeNat (n+1) ++ x,[],[],v⟩
        ⟨0,encodeNat n ++ x,[],[],true::v⟩ := by
      rw [encodeNat,List.replicate_succ]
      exact one _ rfl
    rw [show n+1+2 = 1+(n+2) by omega]
    simpa only [encodeNat,List.replicate_succ,List.cons_append,List.reverse_cons,
      List.append_assoc,List.nil_append] using join _ e (ih (true::v))

theorem initPoly {α : Type} (n : α → ℕ) (x : α → Word) :
    Poly (fun i => encodeNat (n i) ++ x i)
      (fun i => encodeNat (n i) ++ false::x i) := by
  have all (j : Fin 3) : j ∈ [0,1,2] := by fin_cases j <;> decide
  refine ⟨input+1,_,_,ProjectedCensusFV2Triple.compile prep 0 [1,2],fun i => ?_⟩
  have u := join _ (path (n i) (x i) []) (copy (x i) _)
  obtain ⟨ok,e⟩ := finish prep 0 [1,2] all _ _ _ u rfl
  have le : n i+2+(x i).length ≤ (encodeNat (n i) ++ x i).length+1 := by
    simp [encodeNat]; omega
  obtain ⟨stop,out⟩ := stable _ _ _ _ ok le
  exact ⟨stop,out.trans (by simpa using e)⟩
end ProjectedCensusFV2AddrInit

#print axioms ProjectedCensusFV2AddrInit.prep
#print axioms ProjectedCensusFV2AddrInit.copy
#print axioms ProjectedCensusFV2AddrInit.path
#print axioms ProjectedCensusFV2AddrInit.initPoly
