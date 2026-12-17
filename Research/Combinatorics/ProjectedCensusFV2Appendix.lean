module
public import Research.Combinatorics.ProjectedCensusFV2Long
public import Research.Combinatorics.ProjectedCensusFV2Short
public import Research.Combinatorics.ProjectedCensusFV2Bridge
public import Mathlib.Data.Nat.Sqrt

@[expose] public section
namespace ProjectedCensusFV2Appendix
open ProjectedCensusFV2Short ProjectedCensusFV2Long ProjectedCensusFV2RootSearch
open ProjectedCensusFV2Exact ProjectedCensusFV2Masks ProjectedCensusFV2Original
open ProjectedCensusFV2Uniform ProjectedCensusFV8G

def cap (t : ℕ) := Nat.sqrt (Nat.sqrt (2^t))

theorem cap_spec (t l : ℕ) : l ≤ cap t ↔ l^4 ≤ 2^t := by
  rw [cap,Nat.le_sqrt',Nat.le_sqrt',← pow_mul]

def field (t : ℕ) (ht : 0 < t) := ProjectedCensusFV2Explicit.data t ht

def horner {F : Type} [Field F] (x : F) : Word → F
  | [] => 0
  | u::w => x * horner x w + digit F u

theorem horner_spec {F : Type} [Field F] (x : F) (w : Word) :
    horner x w = (word F w).eval x := by
  induction w <;> simp [horner, ProjectedCensusFV2RootSearch.word, *]

abbrev Replies := (t : ℕ) → (ht : 0 < t) → (field t ht).F → List (field t ht).F

def long (d : ℕ) (R : Replies) (t : ℕ) : Group :=
  if ht : 0 < t then
    let D := field t ht
    let _ := D.field
    let _ := D.finite
    let _ := D.dec
    (recover (cap t) d (pairs (2^t) (cap t) D.index (R t ht))).1
  else []

def Listed (R : Replies) (t : ℕ) (ht : 0 < t) (z : Word) : Prop :=
  let _ := (field t ht).field
  ∀ x, horner x z ∈ (R t ht x).take (cap t)

def limit (M c : ℕ) := 1 + 4*(2*(M+2))^c

theorem long_spec (M c N d t : ℕ) (R : Replies) (z : Word)
    (padding : (N+2)^20 ≤ M) (hd : d ≤ N) (ht : 0 < t)
    (upper : t ≤ bound M c) (large : M ≤ (2^t)^2)
    (hz : z.length = d) (ok : Listed R t ht z) :
    z ∈ long d R t ∧ (long d R t).length ≤ limit M c := by
  let D := field t ht
  let _ := D.field
  let _ := D.finite
  let _ := D.dec
  have small := long_room N M (2^t) (cap t) padding large ((cap_spec t _).mp le_rfl)
  obtain ⟨_,len,_,inc⟩ := long_branch _ _ N d D.index (R t ht) small hd
  simp only [long,ht,↓reduceDIte]
  refine ⟨inc z hz (fun x => by rw [← horner_spec]; exact ok x),len.trans ?_⟩
  have le : cap t ≤ (2*(M+2))^c :=
    (Nat.sqrt_le_self _).trans ((Nat.sqrt_le_self _).trans (alphabet_bound M c t upper))
  unfold limit
  omega

def enumerate (M : Verifier → ℕ) (c : ℕ)
    (C : Verifier → ℕ → Cover) (R : Verifier → ℕ → Replies) : CircuitList :=
  fun s d => sweep (M s) c s.n d (acceptB s.n s.o s.gs) (C s)
    (long d (R s d)) (limit (M s) c)

theorem enumeration (M : Verifier → ℕ) (c : ℕ)
    (C : Verifier → ℕ → Cover) (R : Verifier → ℕ → Replies)
    (padding : ∀ s, (s.n+2)^20 ≤ M s)
    (ok : ∀ s, ∃ t, ∃ ht : 0 < t, t ≤ bound (M s) c ∧
      ((2^t)^2 < M s → Correct s.n t (acceptB s.n s.o s.gs) (C s t)) ∧
      (M s ≤ (2^t)^2 → ∀ d ≤ s.n, ∀ z, feasible s d z →
        (∀ x, feasible s d x → x = z) → Listed (R s d) t ht z)) :
    Covers (enumerate M c C R) := by
  intro s d hd z hf hu
  obtain ⟨t,ht,upper,shortOk,longOk⟩ := ok s
  obtain ⟨w,hw,rfl⟩ := hf
  have hz : (w.take d).length = d := by rw [List.length_take,hw.1,min_eq_left hd]
  apply sweep_complete _ _ _ _ _ _ _ _ (by unfold limit; omega) t ht upper _ hz
    ⟨w,hw.1,(acceptB_spec _ _ _ _).mpr hw,rfl⟩ _ shortOk
  · intro large
    exact long_spec _ _ _ _ _ _ _ (padding s) hd ht upper large hz
      (longOk large d hd _ ⟨w,hw,rfl⟩ hu)
  · intro v _ hv
    exact hu _ ⟨v,(acceptB_spec _ _ _ _).mp hv,rfl⟩

def SideAt (s : Verifier) (d t : ℕ) (ht : 0 < t) (x : (field t ht).F)
    (l : Fin t) (v : Bool) : Prop :=
  let D := field t ht
  let _ := D.field
  ∃ w, Accept s.n s.o s.gs w ∧ bit (D.coords (horner x (w.take d)) l) = v

def ForcedReplies (s : Verifier) (d t : ℕ) (ht : 0 < t) (R : Replies) : Prop :=
  ∀ x y, (∀ l v, SideAt s d t ht x l v ↔ bit ((field t ht).coords y l) = v) →
    (R t ht x).length ≤ cap t ∧ y ∈ R t ht x

theorem listed_of_forced (s : Verifier) (d t : ℕ) (ht : 0 < t) (R : Replies)
    (ok : ForcedReplies s d t ht R) (z : Word) (hf : feasible s d z)
    (hu : ∀ x, feasible s d x → x = z) : Listed R t ht z := by
  let D := field t ht
  let _ := D.field
  intro x
  have h := ok x (horner x z) (by
    intro l v
    constructor
    · rintro ⟨w,hw,e⟩
      rw [hu _ ⟨w,hw,rfl⟩] at e
      exact e
    · intro e
      obtain ⟨w,hw,rfl⟩ := hf
      exact ⟨w,hw,e⟩)
  rw [List.take_of_length_le h.1]
  exact h.2

theorem reconstruction (M : Verifier → ℕ) (c : ℕ)
    (C : Verifier → ℕ → Cover) (R : Verifier → ℕ → Replies)
    (padding : ∀ s, (s.n+2)^20 ≤ M s)
    (ok : ∀ s, ∃ t, ∃ ht : 0 < t, t ≤ bound (M s) c ∧
      ((2^t)^2 < M s → Correct s.n t (acceptB s.n s.o s.gs) (C s t)) ∧
      (M s ≤ (2^t)^2 → ∀ d ≤ s.n, ForcedReplies s d t ht (R s d))) :
    let E := enumerate M c C R
    Covers E ∧ (∀ s d, (E s d).length ≤ bound (M s) c * limit (M s) c ∧
      ∀ w ∈ E s d, w.length = d) ∧
    ∀ x, (∀ w, search E x = some w → ValidWitness x w ∧ w.length ≤ x.length) ∧
      (search E x = none ↔ ¬ SAT x) := by
  intro E
  have cov : Covers E := by
    apply enumeration M c C R padding
    intro s
    obtain ⟨t,ht,b,sh,lo⟩ := ok s
    exact ⟨t,ht,b,sh,fun h d hd => listed_of_forced s d t ht _ (lo h d hd)⟩
  exact ⟨cov,fun s d => sweep_size _ _ _ _ _ _ _ _,search_spec _ cov⟩

end ProjectedCensusFV2Appendix

#print axioms ProjectedCensusFV2Appendix.cap
#print axioms ProjectedCensusFV2Appendix.cap_spec
#print axioms ProjectedCensusFV2Appendix.field
#print axioms ProjectedCensusFV2Appendix.horner
#print axioms ProjectedCensusFV2Appendix.horner_spec
#print axioms ProjectedCensusFV2Appendix.long
#print axioms ProjectedCensusFV2Appendix.Listed
#print axioms ProjectedCensusFV2Appendix.limit
#print axioms ProjectedCensusFV2Appendix.long_spec
#print axioms ProjectedCensusFV2Appendix.enumerate
#print axioms ProjectedCensusFV2Appendix.enumeration
#print axioms ProjectedCensusFV2Appendix.SideAt
#print axioms ProjectedCensusFV2Appendix.ForcedReplies
#print axioms ProjectedCensusFV2Appendix.listed_of_forced
#print axioms ProjectedCensusFV2Appendix.reconstruction
