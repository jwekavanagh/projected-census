module
public import Research.Combinatorics.ProjectedCensusFV2Headers

@[expose] public section
namespace ProjectedCensusFV2Literal
open ProjectedCensusFV2Transducer ProjectedCensusFV2Triple ProjectedCensusFV2WireCodec
open ProjectedCensusFV2Envelope (entry)
open ProjectedCensusFV8 ProjectedCensusFV8C ProjectedCensusFV8D ProjectedCensusFV8G
open ProjectedCensusFV2Masks (indexed SAT formula_roundtrip)
open ProjectedCensusFV2Original (ValidWitness)
open ProjectedCensusFV2Reader ProjectedCensusFV2Headers

def escape : Word → Word → Word
  | [],z => false::z
  | v::vs,z => true::v::escape vs z

theorem rewind (h : Bool) (w y v z : Word) :
    Yes (state (.rewind h) w y (escape v z)) ↔
    Yes (state (.lit h) (v.reverse ++ w) y z) := by
  induction v generalizing w with
  | nil => exact forward rfl
  | cons a v ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    apply Iff.trans (forward (t := state (.undo h) w y (a::escape v z)) rfl)
    exact (forward (t := state (.rewind h) (a::w) y (escape v z)) rfl).trans (ih _)

theorem seek (h : Bool) (w y v z : Word) :
    Yes (state (.seek h) w y (escape v z)) ↔
    ∃ i < w.length, ∃ b t, y = encodeNat i ++ b::t ∧
      Yes (state (.lit (h || readWire w i == b)) (v.reverse ++ w) t z) := by
  induction w generalizing y v with
  | nil => exact iff_of_false (reject rfl) (by simp)
  | cons a w ih =>
    cases y with
    | nil => exact iff_of_false (reject rfl) (by simp)
    | cons c y =>
      cases c
      · rw [forward (s := state (.seek h) (a::w) (false::y) (escape v z))
          (t := state (.sign h a) (a::w) y (escape v z)) rfl]
        constructor
        · intro u
          cases y with
          | nil => exact (reject rfl u).elim
          | cons b y =>
            refine ⟨0,by simp,b,y,rfl,?_⟩
            exact (rewind _ _ _ _ _).mp ((forward rfl).mp u)
        · rintro ⟨i,_,b,t,e,u⟩
          cases i with
          | zero =>
            have hy : y = b::t := (List.cons.inj e).2
            subst y
            exact (forward rfl).mpr ((rewind _ _ _ _ _).mpr u)
          | succ i => simp [succ_code] at e
      · have e : Yes (state (.seek h) (a::w) (true::y) (escape v z)) ↔
            Yes (state (.seek h) w y (escape (a::v) z)) := by
          apply Iff.trans (forward (t := state (.mark h) w y (a::escape v z)) rfl)
          exact forward rfl
        rw [e,ih]
        constructor
        · rintro ⟨i,hi,b,t,rfl,u⟩
          exact ⟨i+1,by simpa using hi,b,t,by rw [succ_code,List.cons_append],
            by simpa [readWire] using u⟩
        · rintro ⟨i,hi,b,t,eq,u⟩
          cases i with
          | zero => simp [encodeNat] at eq
          | succ i =>
            rw [succ_code,List.cons_append] at eq
            exact ⟨i,by simpa using hi,b,t,(List.cons.inj eq).2,by simpa [readWire] using u⟩

theorem read_one (h : Bool) (w y z : Word) :
    Yes (state (.lit h) w y (true::z)) ↔
    ∃ i < w.length, ∃ b t, y = encodeNat i ++ b::t ∧
      Yes (state (.lit (h || readWire w i == b)) w t z) := by
  apply Iff.trans (forward (t := state (.beginRead h) w y z) rfl)
  exact (forward (t := state (.seek h) w y (escape [] z)) rfl).trans (seek h w y [] z)

end ProjectedCensusFV2Literal

#print axioms ProjectedCensusFV2Literal.escape
#print axioms ProjectedCensusFV2Literal.rewind
#print axioms ProjectedCensusFV2Literal.seek
#print axioms ProjectedCensusFV2Literal.read_one
