module
public import Research.Combinatorics.ProjectedCensusFV2Evaluator

@[expose] public section
namespace ProjectedCensusFV2WireStack
open ProjectedCensusFV2WireCodec ProjectedCensusFV2Transducer ProjectedCensusFV2Triple
open ProjectedCensusFV8 ProjectedCensusFV8G ProjectedCensusFV8C
open ProjectedCensusFV2Evaluator

abbrev Path := Steps program

theorem prepend {n : ℕ} {s t u : Frame Mode} (e : step program s = some t)
    (h : Path n t u) : Path (n+1) s u := by
  rw [Nat.add_comm]
  exact join _ (one _ e) h

theorem restore (x y z : Word) (a b : Cell) :
    Path z.length (frame (.back a b) x y z) (frame (.back a b) x (z.reverse ++ y) []) := by
  induction z generalizing y with
  | nil => exact ⟨0,le_rfl,rfl⟩
  | cons v z ih =>
    simp only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact prepend (by rfl) (ih (v::y))

theorem back (x y z : Word) :
    Path (z.length+1) (frame (.back none none) x y z) (frame .gate x (z.reverse ++ y) []) :=
  join _ (restore x y z none none) (one _ rfl)

theorem loading (w x z : Word) :
    Path (2*w.length+1) (frame .load (load w x) [] z)
      (frame (.back none none) x [] (w.reverse ++ z)) := by
  induction w generalizing z with
  | nil => exact one _ rfl
  | cons b w ih =>
    simp only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    rw [show 2*(w.length+1)+1 = 2*w.length+1+1+1 by omega]
    exact prepend (t := frame .bit (b::load w x) [] z) rfl (prepend rfl (ih (b::z)))

theorem init (w x : Word) :
    Path (3*w.length+2) (frame .load (load w x) [] []) (frame .gate x w []) := by
  have h := join _ (loading w x []) (back x [] (w.reverse ++ []))
  simpa [show 3*w.length+2 = 2*w.length+1+(w.length+1) by omega] using h

theorem append_scan (v : Bool) (x y z : Word) :
    Path (y.length+1) (frame (.append v) x y z)
      (frame (.back none none) x [v] (y.reverse ++ z)) := by
  induction y generalizing z with
  | nil => exact one _ rfl
  | cons b y ih =>
    simp only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact prepend rfl (ih (b::z))

theorem append_bit (v : Bool) (x y : Word) :
    Path (2*y.length+2) (frame (.append v) x y []) (frame .gate x (y++[v]) []) := by
  have h := join _ (append_scan v x y []) (back x [v] (y.reverse ++ []))
  simpa [show 2*y.length+2 = y.length+1+(y.length+1) by omega] using h

theorem scan (p : Option Cell) (i : ℕ) (x y z : Word) (h : i < y.length) :
    Path i (frame (.seek p) (encodeNat i ++ x) y z)
      (frame (.seek p) (false::x) (y.drop i) ((y.take i).reverse ++ z)) := by
  induction i generalizing y z with
  | zero => exact ⟨0,le_rfl,by simp [encodeNat]⟩
  | succ i ih =>
    cases y with
    | nil => simp at h
    | cons v y =>
      simp only [List.take_succ_cons,List.drop_succ_cons,List.reverse_cons,
        List.append_assoc,List.singleton_append]
      have e : encodeNat (i+1) = true::encodeNat i := by
        simp [encodeNat,List.replicate_succ]
      rw [e,List.cons_append]
      exact prepend rfl (ih y (v::z) (by simpa using h))

theorem read (a : Cell) (i : ℕ) (x y : Word) (h : i < y.length) :
    Path (2*i+1) (frame (.seek (some a)) (encodeNat i ++ x) y [])
      (frame (.back a (some (readWire y i))) x y []) := by
  let v := readWire y i
  let z := (y.take i).reverse ++ ([] : Word)
  have e : (y.drop i).head? = some v := by
    simp [v,readWire,List.getElem?_eq_getElem h]
  have step1 : step program (frame (.seek (some a)) (false::x) (y.drop i) z) =
      some (frame (.back a (some v)) x (y.drop i) z) := by
    simp only [step,frame,e]; rfl
  have u := join _ (join _ (scan (some a) i x y [] h) (one _ step1)) (restore x (y.drop i) z a (some v))
  simpa [z,List.take_append_drop,Nat.min_eq_left h.le,show 2*i+1 = i+1+i by omega] using u

theorem exit (i : ℕ) (y : Word) (h : i < y.length) :
    ∃ t, Path (i+1) (frame (.seek none) (encodeNat i) y []) t ∧
      step program t = none ∧ t.out.reverse = [readWire y i] := by
  let v := readWire y i
  let z := (y.take i).reverse ++ ([] : Word)
  have e : (y.drop i).head? = some v := by
    simp [v,readWire,List.getElem?_eq_getElem h]
  let t : Frame Mode := ⟨.stop,[],y.drop i,z,[v]⟩
  have last : step program (frame (.seek none) [false] (y.drop i) z) = some t := by
    simp only [step,frame,e]; rfl
  have p := scan none i [] y [] h
  rw [List.append_nil] at p
  exact ⟨t,join _ p (one _ last),rfl,rfl⟩

end ProjectedCensusFV2WireStack

#print axioms ProjectedCensusFV2WireStack.prepend
#print axioms ProjectedCensusFV2WireStack.restore
#print axioms ProjectedCensusFV2WireStack.back
#print axioms ProjectedCensusFV2WireStack.loading
#print axioms ProjectedCensusFV2WireStack.init
#print axioms ProjectedCensusFV2WireStack.append_scan
#print axioms ProjectedCensusFV2WireStack.append_bit
#print axioms ProjectedCensusFV2WireStack.scan
#print axioms ProjectedCensusFV2WireStack.read
#print axioms ProjectedCensusFV2WireStack.exit
