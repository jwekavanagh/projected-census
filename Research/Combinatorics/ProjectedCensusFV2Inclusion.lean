module
public import Research.Combinatorics.ProjectedCensusFV2Time

/-! Project a certificate pair on a finite table in linear time. This
proves deterministic polynomial time is included in the verifier class. -/
@[expose] public section
namespace ProjectedCensusFV2Inclusion
open ProjectedCensusFV2Time ProjectedCensusFV2WireCodec ProjectedCensusFV2Transducer
open ProjectedCensusFV2Envelope

def peel : Table 1 0 := fun i top =>
  if i = 0 then
    if top 0 = some true then some (1,fun _ => (none,none),none) else none
  else
    match top 0 with
    | none => none
    | some b => some (0,fun _ => (none,none),some b)

def live (i : Fin 2) (x y : Word) : State 1 0 := ⟨i,fun _ => x,y⟩

theorem halts (x y : Word) (i : Fin 2) :
    tick peel (run peel x.length (live i x y)) = none := by
  induction x generalizing i y with
  | nil => fin_cases i <;> rfl
  | cons b xs ih =>
    rw [List.length_cons,run]
    fin_cases i
    · cases b
      · rfl
      · exact ih y 1
    · exact ih (b::y) 0

def fstWord (x : Word) := result peel x.length x

theorem linear : Time 1 fstWord := by
  apply (polynomial _).mpr
  refine ⟨1,1,enlarge (fun n => n) _ _ ?_ (by intro n; simp)⟩
  exact ⟨1,0,peel,fun x => ⟨by
    unfold Halted
    have e : start (q := 1) (k := 0) x = live 0 x [] := by
      unfold start live
      congr 1
      funext i
      fin_cases i
      rfl
    rw [e]
    exact halts x [] 0,rfl⟩⟩

theorem output (x y v : Word) :
    (run peel (entry x ++ y).length (live 0 (entry x ++ y) v)).rev = x.reverse ++ v := by
  induction x generalizing v with
  | nil => rfl
  | cons b xs ih =>
    rw [entry,List.cons_append,List.cons_append,List.length_cons,List.length_cons,
      List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (b::v)

theorem pair (x y : Word) : fstWord (entry x ++ y) = x := by
  have e : start (q := 1) (k := 0) (entry x ++ y) = live 0 (entry x ++ y) [] := by
    unfold start live
    congr 1
    funext i
    fin_cases i
    rfl
  simp only [fstWord,result,e,output,List.append_nil,List.reverse_reverse]

theorem subset (L : Language) (h : P L) : NP L := by
  obtain ⟨D,hd,ok⟩ := h
  refine ⟨0,D ∘ fstWord,sequential 1 le_rfl _ _ linear hd,fun x => ?_⟩
  obtain ⟨b,e,hb⟩ := ok x
  constructor
  · intro hx
    exact ⟨[],Nat.zero_le _,by simp only [Function.comp_apply,pair,e,hb.mpr hx]⟩
  · rintro ⟨y,_,hy⟩
    exact hb.mp (by simpa [pair,e] using hy)

theorem collapse (S : Language) (red : ∀ L, NP L → Reduces L S) (h : P S) : P = NP := by
  funext L
  exact propext ⟨subset L,fun hl => transfer 1 le_rfl L S (red L hl) h⟩

end ProjectedCensusFV2Inclusion

#print axioms ProjectedCensusFV2Inclusion.peel
#print axioms ProjectedCensusFV2Inclusion.live
#print axioms ProjectedCensusFV2Inclusion.halts
#print axioms ProjectedCensusFV2Inclusion.fstWord
#print axioms ProjectedCensusFV2Inclusion.linear
#print axioms ProjectedCensusFV2Inclusion.output
#print axioms ProjectedCensusFV2Inclusion.pair
#print axioms ProjectedCensusFV2Inclusion.subset
#print axioms ProjectedCensusFV2Inclusion.collapse
