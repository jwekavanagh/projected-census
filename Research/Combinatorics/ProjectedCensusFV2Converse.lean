module
public import Research.Combinatorics.ProjectedCensusFV2Predicate
public import Research.Combinatorics.ProjectedCensusFV2Transfer

@[expose] public section
namespace ProjectedCensusFV2Converse
open ProjectedCensusFV8C ProjectedCensusFV8G ProjectedCensusFV2Masks
open ProjectedCensusFV2Original ProjectedCensusFV2Predicate ProjectedCensusFV2Bridge
open ProjectedCensusFV2Selector

abbrev Word := List Bool
abbrev Decision := Word → Bool

def Decides (D : Decision) := ∀ x, D x = true ↔ SAT x

def query (s : Verifier) (x : Word) := encode s (matchExpr s.n x)

def sizeBound (s : Verifier) := envelopeFor s (4*s.n+1)

theorem query_spec (s : Verifier) (x : Word) :
    (query s x).length ≤ sizeBound s ∧ (SAT (query s x) ↔ feasible s x.length x) := by
  have bd : bounded s.n (matchExpr s.n x) := by
    unfold matchExpr
    split
    · exact guard_bounded _ _ _ (by omega)
    · trivial
  have sz : size (matchExpr s.n x) ≤ 4*s.n+1 := by
    unfold matchExpr
    split <;> simp only [guard_size,size] <;> omega
  obtain ⟨le,eq⟩ := encode_spec s _ bd _ sz
  refine ⟨le,eq.trans (exists_congr fun w => and_congr_right fun hw => ?_)⟩
  rw [← hw.1,match_spec]

def extend (D : Decision) (s : Verifier) : ℕ → Word × Inputs
  | 0 => ([],[])
  | j+1 =>
    let a := extend D s j
    let q := query s (a.1 ++ [false])
    (a.1 ++ [!D q],q::a.2)

theorem extend_spec (D : Decision) (ok : Decides D) (s : Verifier) (d : ℕ) (hd : d ≤ s.n) :
    let a := extend D s d
    a.1.length = d ∧ a.2.length = d ∧ (∀ q ∈ a.2, q.length ≤ sizeBound s) ∧
      (VSat s → feasible s d a.1) := by
  induction d with
  | zero =>
    refine ⟨rfl,rfl,by simp [extend],?_⟩
    rintro ⟨w,hw⟩
    exact ⟨w,hw,rfl⟩
  | succ j ih =>
    obtain ⟨len,n,sz,live⟩ := ih (by omega)
    let x := (extend D s j).1
    have hq := query_spec s (x ++ [false])
    have e : D (query s (x ++ [false])) = true ↔ feasible s (j+1) (x ++ [false]) := by
      rw [ok,hq.2,List.length_append,List.length_singleton,len]
    simp only [extend,List.length_append,len,List.length_cons,n]
    refine ⟨by trivial,by trivial,?_,?_⟩
    · intro q h
      rcases List.mem_cons.mp h with rfl|h
      · exact hq.1
      · exact sz q h
    · intro sat
      obtain ⟨w,hw,hx⟩ := live sat
      have lt : j < w.length := by rw [hw.1]; omega
      change feasible s (j+1) (x ++ [!D (query s (x ++ [false]))])
      cases h : D (query s (x ++ [false])) with
      | true => exact e.mp h
      | false =>
        have step := List.take_succ_eq_append_getElem lt
        rw [hx] at step
        cases bit : w[j] with
        | true => exact ⟨w,hw,by rw [step,bit]; rfl⟩
        | false =>
          have := e.mpr ⟨w,hw,by rw [step,bit]⟩
          exact Bool.false_ne_true (h.symm.trans this) |>.elim

def enumerate (D : Decision) : CircuitList :=
  fun s d => if D (query s []) then [(extend D s d).1] else []

theorem enumerates (D : Decision) (ok : Decides D) :
    Covers (enumerate D) ∧ ∀ s d, d ≤ s.n →
      (enumerate D s d = [] ↔ ¬ VSat s) ∧
      (VSat s → ∃ z, enumerate D s d = [z] ∧ feasible s d z ∧ z.length = d) := by
  have test (s : Verifier) : D (query s []) = true ↔ VSat s := by
    rw [ok,(query_spec s []).2]
    exact ⟨fun ⟨w,hw,_⟩ => ⟨w,hw⟩,fun ⟨w,hw⟩ => ⟨w,hw,rfl⟩⟩
  constructor
  · intro s d hd z hz hu
    obtain ⟨w,hw,_⟩ := hz
    have sat : VSat s := ⟨w,hw⟩
    simp [enumerate,test,sat,hu _ ((extend_spec D ok s d hd).2.2.2 sat)]
  · intro s d hd
    have e := extend_spec D ok s d hd
    refine ⟨by simp [enumerate,test],fun sat =>
      ⟨_,by simp [enumerate,test,sat],e.2.2.2 sat,e.1⟩⟩

def comparator (D : Decision) : Comparator :=
  fun xs i => if i.val = 0 then !D (xs.get i) else D (xs.get i)

theorem positive_arity (D : Decision) (ok : Decides D) :
    Threshold (fun _ => 1) (fun i v => v i) (answer (comparator D)) := by
  intro xs pos eq
  have e := eq 0 pos
  rw [← ok] at e
  change 0 < xs.length at pos
  simp only [answer, pos, ↓reduceDIte, comparator, ↓reduceIte,List.get_eq_getElem] at e
  cases h : D xs[0] <;> simp [h] at e

theorem selective (D : Decision) (ok : Decides D) :
    Selects SAT (chooseMember D) ∧
    ∀ x, evaluate (identityReduction Word) D x = true ↔ SAT x := by
  constructor
  · have e : SAT = fun x => D x = true := funext fun x => propext (ok x).symm
    rw [e]
    exact reverse_selector D
  · intro x
    rw [identity_spec,ok]

end ProjectedCensusFV2Converse

#print axioms ProjectedCensusFV2Converse.Decides
#print axioms ProjectedCensusFV2Converse.query
#print axioms ProjectedCensusFV2Converse.sizeBound
#print axioms ProjectedCensusFV2Converse.query_spec
#print axioms ProjectedCensusFV2Converse.extend
#print axioms ProjectedCensusFV2Converse.extend_spec
#print axioms ProjectedCensusFV2Converse.enumerate
#print axioms ProjectedCensusFV2Converse.enumerates
#print axioms ProjectedCensusFV2Converse.comparator
#print axioms ProjectedCensusFV2Converse.positive_arity
#print axioms ProjectedCensusFV2Converse.selective
