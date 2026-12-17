module
public import Research.Combinatorics.ProjectedCensusFV2GateSteps

/-! One fixed finite machine evaluates every verifier, with a quadratic
clock in the gate and input count. Internal input preparation is separate. -/
@[expose] public section
namespace ProjectedCensusFV2VerifiedEval
open ProjectedCensusFV2WireCodec ProjectedCensusFV2Transducer ProjectedCensusFV2Triple
open ProjectedCensusFV8 ProjectedCensusFV8G ProjectedCensusFV8C
open ProjectedCensusFV2Evaluator ProjectedCensusFV2WireStack

def fuel (n : ℕ) := 3*n+2+n*(6*n+12)+n+1

theorem fuel_mono {m n : ℕ} (h : m ≤ n) : fuel m ≤ fuel n := by
  unfold fuel
  gcongr

theorem machine_spec (s : Verifier) (w : Word) (hw : w.length = s.n) (N : ℕ)
    (hn : s.n+s.gs.length ≤ N) :
    Halted machine (fuel N) (input s w) ∧
    result machine (fuel N) (input s w) = [acceptB s.n s.o s.gs w] := by
  have initial := init w (tape s.gs s.o)
  have main := ProjectedCensusFV2GateSteps.execute s.gs s.o w (by rw [hw]; exact s.hw)
  have ho : s.o < (ProjectedCensusFV8.run w s.gs).length := by
    rw [run_length,hw]
    exact s.ho
  obtain ⟨t,p,stop,out⟩ := ProjectedCensusFV2WireStack.exit _ _ ho
  have done := join _ (join _ initial main) (prepend (s := frame .gate
    (false::encodeNat s.o) (ProjectedCensusFV8.run w s.gs) []) rfl p)
  have h : 3*w.length+2+s.gs.length*(6*(w.length+s.gs.length)+12)+(s.o+1+1) ≤ fuel N := by
    have lo := s.ho
    have u := Nat.mul_le_mul (by omega : s.gs.length ≤ N)
      (by omega : 6*(w.length+s.gs.length)+12 ≤ 6*N+12)
    unfold fuel
    omega
  obtain ⟨halt,eq⟩ := finish program .load labels complete (input s w) t (fuel N) (relax _ done h) stop
  exact ⟨halt,eq.trans (out.trans (by simp [acceptB,hw]))⟩

theorem accept_iff (s : Verifier) (w : Word) (hw : w.length = s.n) :
    result machine (fuel (encode s s.n).length) (input s w) = [true] ↔
    Accept s.n s.o s.gs w := by
  rw [(machine_spec s w hw _ (codec s s.n []).2.1).2,← acceptB_spec]
  simp

theorem load_length (w x : Word) : (load w x).length = 2*w.length+1+x.length := by
  induction w with
  | nil => simp [load,Nat.add_comm]
  | cons a w ih => simp only [load,List.length_cons,ih]; omega

theorem tape_length (gs : List Gate) (n N : ℕ) (h : wellFormed n gs) (hn : n+gs.length ≤ N) :
    (gs.flatMap gateCode).length ≤ gs.length*(2*N+8) := by
  induction gs generalizing n with
  | nil => simp
  | cons g gs ih =>
    rw [List.length_cons] at hn
    have le := ih (n+1) h.2 (by omega)
    have hg : (gateCode g).length ≤ 2*N+8 := by
      cases g with
      | constant v => simp [gateCode]
      | binary i j r s t u =>
        have h' : i < n ∧ j < n := h.1
        simp [gateCode,encodeNat]
        omega
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul gs.length]
    omega

theorem input_length (s : Verifier) (w : Word) (hw : w.length = s.n) (N : ℕ)
    (hn : s.n+s.gs.length ≤ N) : (input s w).length ≤ fuel N := by
  have le := (tape_length _ _ _ s.hw hn).trans (Nat.mul_le_mul
    (by omega : s.gs.length ≤ N) (by omega : 2*N+8 ≤ 6*N+12))
  have ho := s.ho
  simp only [input,load_length,tape,List.length_append,List.length_cons,encodeNat,
    List.length_replicate,List.length_nil,fuel]
  omega

end ProjectedCensusFV2VerifiedEval

#print axioms ProjectedCensusFV2VerifiedEval.fuel
#print axioms ProjectedCensusFV2VerifiedEval.fuel_mono
#print axioms ProjectedCensusFV2VerifiedEval.machine_spec
#print axioms ProjectedCensusFV2VerifiedEval.accept_iff
#print axioms ProjectedCensusFV2VerifiedEval.load_length
#print axioms ProjectedCensusFV2VerifiedEval.tape_length
#print axioms ProjectedCensusFV2VerifiedEval.input_length
