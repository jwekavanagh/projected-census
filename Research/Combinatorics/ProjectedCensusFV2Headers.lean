module
public import Research.Combinatorics.ProjectedCensusFV2Reader

@[expose] public section
namespace ProjectedCensusFV2Headers
open ProjectedCensusFV2Transducer ProjectedCensusFV2Triple ProjectedCensusFV2WireCodec
open ProjectedCensusFV2Envelope (entry)
open ProjectedCensusFV8 ProjectedCensusFV8C ProjectedCensusFV8D ProjectedCensusFV8G
open ProjectedCensusFV2Masks (indexed SAT formula_roundtrip)
open ProjectedCensusFV2Original (ValidWitness)
open ProjectedCensusFV2Reader

theorem hop (p : PC) (x y z : Word) {s : Frame PC}
    (h : step program s = some (state p x y z)) : Yes s ↔ Yes (state p x y z) := forward h

theorem paired (x w z : Word) :
    Yes (state .raw (entry x ++ w) [] z) ↔ Yes (state .reverse w [] (x.reverse ++ z)) := by
  induction x generalizing z with
  | nil => exact forward rfl
  | cons b xs ih =>
    rw [hop .bit (b::(entry xs ++ w)) [] z (s := state .raw (entry (b::xs) ++ w) [] z) rfl,
      List.reverse_cons,List.append_assoc,List.singleton_append]
    exact (forward (t := state .raw (entry xs ++ w) [] (b::z)) rfl).trans (ih _)

theorem reverse (w y z : Word) :
    Yes (state .reverse w y z) ↔ Yes (state .vars w (z.reverse ++ y) []) := by
  induction z generalizing y with
  | nil => exact forward rfl
  | cons b z ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact (forward (t := state .reverse w (b::y) z) rfl).trans (ih _)

theorem restore (w y z : Word) :
    Yes (state .restore w y z) ↔ Yes (state .count (z.reverse ++ w) y []) := by
  induction z generalizing w with
  | nil => exact forward rfl
  | cons b z ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact (forward (t := state .restore (b::w) y z) rfl).trans (ih _)

theorem succ_code (n : ℕ) : encodeNat (n+1) = true::encodeNat n := by
  simp [encodeNat,List.replicate_succ]

theorem vars (w y z : Word) :
    Yes (state .vars w y z) ↔
      ∃ t, y = encodeNat w.length ++ t ∧ Yes (state .count (z.reverse ++ w) t []) := by
  induction w generalizing y z with
  | nil =>
    cases y with
    | nil => exact iff_of_false (reject rfl) (by simp [encodeNat])
    | cons b y =>
      cases b
      · simpa [encodeNat] using (forward (s := state .vars [] (false::y) z)
          (t := state .restore [] y z) rfl).trans (restore [] y z)
      · exact iff_of_false (reject rfl) (by simp [encodeNat])
  | cons b w ih =>
    simp only [List.length_cons,succ_code,List.cons_append]
    cases y with
    | nil => exact iff_of_false (reject rfl) (by simp)
    | cons a y =>
      cases a
      · exact iff_of_false (reject rfl) (by simp)
      · simpa using (forward (s := state .vars (b::w) (true::y) z)
          (t := state .vars w y (b::z)) rfl).trans (ih y (b::z))

theorem count (p : PC) (w y z : Word) (hp : p = .count ∨ p = .size) :
    Yes (state p w y z) ↔
      ∃ n t, y = encodeNat n ++ t ∧
        Yes (state (if p = .count then .clause else .lit false) w t (List.replicate n true ++ z)) := by
  induction y generalizing z with
  | nil =>
    apply iff_of_false
    · rcases hp with rfl|rfl <;> exact reject rfl
    · simp [encodeNat]
  | cons a y ih =>
    cases a
    · constructor
      · intro h
        refine ⟨0,y,rfl,?_⟩
        rcases hp with rfl|rfl <;> exact (forward rfl).mp h
      · rintro ⟨n,t,h,e⟩
        cases n with
        | zero =>
          have : y = t := (List.cons.inj h).2
          subst t
          rcases hp with rfl|rfl <;> exact (forward rfl).mpr e
        | succ n => simp [succ_code] at h
    · have e : step program (state p w (true::y) z) = some (state p w y (true::z)) := by
        rcases hp with rfl|rfl <;> rfl
      rw [forward e,ih]
      constructor
      · rintro ⟨n,t,rfl,h⟩
        exact ⟨n+1,t,by rw [succ_code,List.cons_append],by simpa [List.replicate_succ'] using h⟩
      · rintro ⟨n,t,h,u⟩
        cases n with
        | zero => simp [encodeNat] at h
        | succ n =>
          rw [succ_code,List.cons_append] at h
          exact ⟨n,t,(List.cons.inj h).2,by simpa [List.replicate_succ'] using u⟩

end ProjectedCensusFV2Headers

#print axioms ProjectedCensusFV2Headers.hop
#print axioms ProjectedCensusFV2Headers.paired
#print axioms ProjectedCensusFV2Headers.reverse
#print axioms ProjectedCensusFV2Headers.restore
#print axioms ProjectedCensusFV2Headers.succ_code
#print axioms ProjectedCensusFV2Headers.vars
#print axioms ProjectedCensusFV2Headers.count
