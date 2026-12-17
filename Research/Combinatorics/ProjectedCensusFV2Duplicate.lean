module
public import Research.Combinatorics.ProjectedCensusFV2Stream
public import Research.Combinatorics.ProjectedCensusFV2Carry

/-! Duplicate an input as a self-delimiting pair. -/
@[expose] public section
namespace ProjectedCensusFV2Duplicate
open ProjectedCensusFV2Triple ProjectedCensusFV2WireCodec ProjectedCensusFV2Time
open ProjectedCensusFV2Transducer ProjectedCensusFV2Envelope

def program : Code (Fin 4)
  | 0,some _,_,_ => some (1,.stay,.stay,.stay,some true)
  | 0,none,_,_ => some (2,.stay,.stay,.stay,some false)
  | 1,some b,_,_ => some (0,.pop,.put b,.stay,some b)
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
      ⟨2,[],x.reverse ++ y,[],(entry x).reverse ++ v⟩ := by
  induction x generalizing y v with
  | nil => exact one _ rfl
  | cons b x ih =>
    have p : Steps program 2 ⟨0,b::x,y,[],v⟩ ⟨0,x,b::y,[],b::true::v⟩ := ⟨2,le_rfl,rfl⟩
    simpa [entry,show 2*(x.length+1)+1 = 2+(2*x.length+1) by omega] using
      join _ p (ih (b::y) (b::true::v))

def pair (x : Word) := entry x ++ x

theorem linear : Time 1 pair := by
  have all (i : Fin 4) : i ∈ [0,1,2,3] := by fin_cases i <;> decide
  apply (polynomial _).mpr
  refine ⟨4,1,enlarge (fun n => 4*n+2) _ _ ?_ (by intro n; rw [pow_one]; omega)⟩
  refine ⟨_,_,ProjectedCensusFV2Triple.compile program 0 [1,2,3],fun x => ?_⟩
  have u := join _ (prefix_path x [] []) (transfer (x.reverse ++ []) [] ((entry x).reverse ++ []))
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse] at u
  have e := join _ u (output x (entry x).reverse)
  rw [show 2*x.length+1+(x.length+1)+x.length = 4*x.length+2 by omega] at e
  obtain ⟨stop,eq⟩ := finish program 0 [1,2,3] all x _ _ e rfl
  exact ⟨stop,by simpa [pair] using eq⟩

theorem retain (f : FunctionOnBits) (h : Time 1 f) : Time 1 (fun x => f x ++ x) := by
  have e := sequential 1 le_rfl _ _ linear (ProjectedCensusFV2Carry.poly f h)
  simpa only [Function.comp_def,pair,ProjectedCensusFV2Carry.pair] using e

end ProjectedCensusFV2Duplicate

#print axioms ProjectedCensusFV2Duplicate.program
#print axioms ProjectedCensusFV2Duplicate.output
#print axioms ProjectedCensusFV2Duplicate.transfer
#print axioms ProjectedCensusFV2Duplicate.prefix_path
#print axioms ProjectedCensusFV2Duplicate.pair
#print axioms ProjectedCensusFV2Duplicate.linear
#print axioms ProjectedCensusFV2Duplicate.retain
