module
public import Research.Combinatorics.ProjectedCensusFV2WireStack

@[expose] public section
namespace ProjectedCensusFV2GateSteps
open ProjectedCensusFV2WireCodec ProjectedCensusFV2Transducer ProjectedCensusFV2Triple
open ProjectedCensusFV8 ProjectedCensusFV8G ProjectedCensusFV8C
open ProjectedCensusFV2Evaluator ProjectedCensusFV2WireStack

theorem truth (a b r s t u : Bool) (x y : Word) :
    Path 4 (frame (.first a b) (r::s::t::u::x) y [])
      (frame (.append (if a then (if b then u else t) else (if b then s else r))) x y []) := by
  cases a <;> cases b <;> exact ⟨4,le_rfl,rfl⟩

theorem binary (i j : ℕ) (r s t u : Bool) (x y : Word) (hi : i < y.length) (hj : j < y.length) :
    let g := Gate.binary i j r s t u
    Path (6*y.length+12) (frame .gate (gateCode g ++ x) y [])
      (frame .gate x (y++[g.eval (readWire y)]) []) := by
  intro g
  let a := readWire y i
  let b := readWire y j
  let xs := r::s::t::u::x
  let ys := encodeNat j ++ xs
  have start : Path 2 (frame .gate (gateCode g ++ x) y [])
      (frame (.seek (some none)) (encodeNat i ++ ys) y []) := by
    simp only [g,gateCode,List.cons_append,List.append_assoc]
    exact ⟨2,le_rfl,rfl⟩
  have first := join _ start (read none i ys y hi)
  have second := prepend (s := frame (.back none (some a)) ys y []) rfl (read (some a) j xs y hj)
  have last := prepend (s := frame (.back (some a) (some b)) xs y []) rfl (truth a b r s t u x y)
  have p := join _ (join _ (join _ first second) last) (append_bit (g.eval (readWire y)) x y)
  exact relax _ p (by omega)

theorem gate_steps (g : Gate) (x y : Word) (h : g.valid y.length) :
    Path (6*y.length+12) (frame .gate (gateCode g ++ x) y [])
      (frame .gate x (y++[g.eval (readWire y)]) []) := by
  cases g with
  | binary i j r s t u => exact binary i j r s t u x y h.1 h.2
  | constant b =>
    have start : Path 3 (frame .gate (gateCode (.constant b) ++ x) y [])
        (frame (.append b) x y []) := ⟨3,le_rfl,rfl⟩
    exact relax _ (join _ start (append_bit b x y)) (by omega)

theorem execute (gs : List Gate) (o : ℕ) (y : Word) (h : wellFormed y.length gs) :
    Path (gs.length*(6*(y.length+gs.length)+12)) (frame .gate (tape gs o) y [])
      (frame .gate (false::encodeNat o) (ProjectedCensusFV8.run y gs) []) := by
  induction gs generalizing y with
  | nil => exact ⟨0,Nat.zero_le _,rfl⟩
  | cons g gs ih =>
    let y' := y++[g.eval (readWire y)]
    have l : y'.length = y.length+1 := by simp [y']
    have next := ih y' (by rw [l]; exact h.2)
    have start := gate_steps g (tape gs o) y h.1
    rw [show tape (g::gs) o = gateCode g ++ tape gs o by simp [tape],ProjectedCensusFV8.run]
    apply relax _ (join _ start next)
    rw [l,List.length_cons,show y.length+1+gs.length = y.length+(gs.length+1) by omega,
      Nat.succ_mul gs.length]
    omega

end ProjectedCensusFV2GateSteps

#print axioms ProjectedCensusFV2GateSteps.truth
#print axioms ProjectedCensusFV2GateSteps.binary
#print axioms ProjectedCensusFV2GateSteps.gate_steps
#print axioms ProjectedCensusFV2GateSteps.execute
