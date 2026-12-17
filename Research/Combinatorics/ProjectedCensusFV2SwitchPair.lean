module
public import Research.Combinatorics.ProjectedCensusFV2PolyLoop

public import Research.Combinatorics.ProjectedCensusFV2TruthTable
@[expose] public section
namespace ProjectedCensusFV2SwitchPair
open ProjectedCensusFV2Triple ProjectedCensusFV2WireCodec ProjectedCensusFV2Time
open ProjectedCensusFV2Transducer
open ProjectedCensusFV2Envelope (Bound num input entry)
open ProjectedCensusFV2PolyLoop
open ProjectedCensusFV8C (encodeNat)
open ProjectedCensusFV8F (msbValue)

def program : Code (Fin 6)
  | 4,some true,_,_ => some (5,.pop,.stay,.stay,none)
  | 4,some false,_,_ => some (0,.pop,.stay,.stay,none)
  | 5,some b,_,_ => some (4,.pop,.put b,.stay,none)
  | 0,some _,_,_ => some (1,.stay,.stay,.stay,some true)
  | 0,none,_,_ => some (2,.stay,.stay,.stay,some false)
  | 1,some b,_,_ => some (0,.pop,.stay,.stay,some b)
  | 2,_,some b,_ => some (2,.stay,.pop,.put b,none)
  | 2,_,none,_ => some (3,.stay,.stay,.stay,none)
  | 3,_,_,some b => some (3,.stay,.stay,.pop,some b)
  | _,_,_,_ => none

theorem output (z v : Word) :
    Steps program z.length ⟨3,[],[],z,v⟩ ⟨3,[],[],[],z.reverse ++ v⟩ := by
  induction z generalizing v with
  | nil => exact ⟨0,le_rfl,rfl⟩
  | cons b z ih =>
    rw [List.length_cons,Nat.add_comm,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact join _ (one _ rfl) (ih (b::v))

theorem transfer (y z v : Word) :
    Steps program (y.length+1) ⟨2,[],y,z,v⟩ ⟨3,[],[],y.reverse ++ z,v⟩ := by
  induction y generalizing z with
  | nil => exact one _ rfl
  | cons b y ih =>
    rw [List.length_cons,Nat.add_comm (y.length+1),List.reverse_cons,List.append_assoc,List.singleton_append]
    exact join _ (one _ rfl) (ih (b::z))

theorem prefix_path (x y v : Word) :
    Steps program (2*x.length+1) ⟨0,x,y,[],v⟩
      ⟨2,[],y,[],(entry x).reverse ++ v⟩ := by
  induction x generalizing v with
  | nil => exact one _ rfl
  | cons b x ih =>
    have p : Steps program 2 ⟨0,b::x,y,[],v⟩ ⟨0,x,y,[],b::true::v⟩ := ⟨2,le_rfl,rfl⟩
    simpa [entry,show 2*(x.length+1)+1 = 2+(2*x.length+1) by omega] using
      join _ p (ih (b::true::v))

theorem read (x y z : Word) :
    Steps program (2*x.length+1) ⟨4,entry x ++ y,z,[],[]⟩
      ⟨0,y,x.reverse ++ z,[],[]⟩ := by
  induction x generalizing z with
  | nil => exact one _ rfl
  | cons b x ih =>
    have e : Steps program 2 ⟨4,entry (b::x) ++ y,z,[],[]⟩
        ⟨4,entry x ++ y,b::z,[],[]⟩ := ⟨2,le_rfl,rfl⟩
    simpa [show 2*(x.length+1)+1 = 2+(2*x.length+1) by omega] using join _ e (ih (b::z))

theorem swap {α : Type} (x y : α → Word) :
    Poly (fun i => entry (x i) ++ y i) (fun i => entry (y i) ++ x i) := by
  have all (i : Fin 6) : i ∈ [4,0,1,2,3,5] := by fin_cases i <;> decide
  refine ⟨4*input+3,_,_,ProjectedCensusFV2Triple.compile program 4 [0,1,2,3,5],fun i => ?_⟩
  have a := join _ (read (x i) (y i) []) (prefix_path (y i) _ [])
  have u := join _ a (transfer _ [] _)
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse] at u
  have e := join _ u (output (x i) (entry (y i)).reverse)
  obtain ⟨stop,eq⟩ := finish program 4 [0,1,2,3,5] all _ _ _ e rfl
  have le : 2*(x i).length+1+(2*(y i).length+1)+((x i).length+1)+(x i).length ≤
      4*(entry (x i) ++ y i).length+3 := by
    have len (w : Word) : w.length ≤ (entry w).length := by
      induction w <;> simp [entry]; omega
    rw [List.length_append]
    have := len (x i)
    omega
  obtain ⟨ok,out⟩ := stable _ _ _ _ stop le
  exact ⟨ok,out.trans (by simpa using eq)⟩
end ProjectedCensusFV2SwitchPair

#print axioms ProjectedCensusFV2SwitchPair.program
#print axioms ProjectedCensusFV2SwitchPair.output
#print axioms ProjectedCensusFV2SwitchPair.transfer
#print axioms ProjectedCensusFV2SwitchPair.prefix_path
#print axioms ProjectedCensusFV2SwitchPair.read
#print axioms ProjectedCensusFV2SwitchPair.swap
