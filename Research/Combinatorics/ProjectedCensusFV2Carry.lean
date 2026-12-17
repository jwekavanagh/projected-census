module
public import Research.Combinatorics.ProjectedCensusFV2Drain

/-! Apply a transducer to the self-delimiting first component and keep
the second component verbatim. -/
@[expose] public section
namespace ProjectedCensusFV2Carry
open ProjectedCensusFV2Transducer ProjectedCensusFV2WireCodec
open ProjectedCensusFV2Splice ProjectedCensusFV2SpliceSteps ProjectedCensusFV2Composition
open ProjectedCensusFV2Time ProjectedCensusFV2Envelope
variable {q k : ℕ}
open ProjectedCensusFV2Inclusion
open ProjectedCensusFV2Drain (extra)

theorem final_state {r l : ℕ} (M : Table q k) (N : Table r l)
    (x : Word) (n t : ℕ) (h : Halted M n x) :
    ∃ i ≤ n+1+(result M n x).length+1+t,
      run (chain M N) i (start x) =
        last q (run M n (start x)).tapes (run N t (start (result M n x))) := by
  obtain ⟨i,hi,e⟩ := before M N (start x) n
  rw [initial] at e
  let s := run M n (start x)
  have step : tick (chain M N) (first r l s) = some (copying q r l s.tapes s.rev []) := by
    rw [begin_tick,show tick M s = none from h]
  refine ⟨i+(s.rev.length+1+1)+t,?_,?_⟩
  · rw [result,List.length_reverse]
    unfold s
    omega
  rw [run_add,run_add,e,run,step]
  change run _ t (run _ (s.rev.length+1) (copying q r l s.tapes s.rev [])) = _
  rw [during,List.append_nil,after]
  rfl

def remaining (x : Word) := ((run peel x.length (start x)).tapes 0).tail

def carry (f : FunctionOnBits) (x : Word) := f (fstWord x) ++ remaining x

theorem start_live (x : Word) : start (q := 1) (k := 0) x = live 0 x [] := by
  unfold start live
  congr 1
  funext i
  fin_cases i
  rfl

theorem residual (x v : Word) (i : Fin 2) :
    ((run peel x.length (live i x v)).tapes 0).length ≤ x.length := by
  induction x generalizing i v with
  | nil => exact le_rfl
  | cons b x ih =>
    rw [List.length_cons,run]
    fin_cases i
    · cases b
      · exact le_rfl
      · exact Nat.le_succ_of_le (ih v 1)
    · exact Nat.le_succ_of_le (ih (b::v) 0)

theorem pair (x y : Word) (f : FunctionOnBits) : carry f (entry x ++ y) = f x ++ y := by
  have h (v : Word) : ((run peel (entry x ++ y).length (live 0 (entry x ++ y) v)).tapes 0).tail = y := by
    induction x generalizing v with
    | nil => rfl
    | cons b xs ih =>
      rw [entry,List.cons_append,List.cons_append,List.length_cons,List.length_cons]
      exact ih (b::v)
  rw [carry,ProjectedCensusFV2Inclusion.pair,remaining,start_live,h]

theorem execute (M : Table q k) (x : Word) (t u : ℕ) (h : Halted M t (fstWord x))
    (le : 3*x.length+3+t ≤ u) :
    Halted (extra (chain peel M)) u x ∧ result (extra (chain peel M)) u x =
      result M t (fstWord x) ++ remaining x := by
  have hp : Halted peel x.length x := by rw [Halted,start_live]; exact halts x [] 0
  obtain ⟨i,hi,e⟩ := final_state peel M x x.length t hp
  have stop : Halted (chain peel M) i x := by
    rw [Halted,e,end_tick]
    unfold Halted fstWord at h
    rw [h]
    rfl
  have tape : ((run (chain peel M) i (start x)).tapes 0).tail = remaining x := by
    rw [e]
    change (merge (run peel x.length (start x)).tapes [] (run M t (start (fstWord x))).tapes (left k (0 : Fin 1))).tail = _
    rw [merge_left]
    rfl
  have fit : i+1+((run (chain peel M) i (start x)).tapes 0).tail.length ≤ u := by
    rw [tape,remaining,start_live,List.length_tail]
    have := residual x [] 0
    have := ProjectedCensusFV2Composition.length peel x.length x
    omega
  obtain ⟨halt,out⟩ := ProjectedCensusFV2Drain.append _ x i u stop fit
  exact ⟨halt,out.trans (by rw [tape,result,e]; rfl)⟩

theorem poly (f : FunctionOnBits) (h : Time 1 f) : Time 1 (carry f) := by
  obtain ⟨B,d,q,k,M,hM⟩ := (polynomial f).mp h
  let P : Bound := 3*input+3+num B*(input+2)^d
  refine ⟨ProjectedCensusFV2Charges.power P,_,_,extra (chain peel M),fun x => ?_⟩
  have len : (fstWord x).length ≤ x.length := ProjectedCensusFV2Composition.length _ _ _
  have le : 3*x.length+3+B*((fstWord x).length+2)^d ≤ P.val x.length :=
    Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right len 2) _))
  obtain ⟨halt,eq⟩ := execute M x _ _ (hM (fstWord x)).1
    (le.trans (ProjectedCensusFV2Charges.dyadic P _ 1 le_rfl))
  exact ⟨halt,eq.trans (by rw [(hM _).2]; rfl)⟩

end ProjectedCensusFV2Carry

#print axioms ProjectedCensusFV2Carry.final_state
#print axioms ProjectedCensusFV2Carry.remaining
#print axioms ProjectedCensusFV2Carry.carry
#print axioms ProjectedCensusFV2Carry.start_live
#print axioms ProjectedCensusFV2Carry.residual
#print axioms ProjectedCensusFV2Carry.pair
#print axioms ProjectedCensusFV2Carry.execute
#print axioms ProjectedCensusFV2Carry.poly
