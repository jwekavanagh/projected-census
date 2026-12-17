module
public import Research.Combinatorics.ProjectedCensusFV2Syntax
public import Research.Combinatorics.ProjectedCensusFV2Bounded

/-! Transfer between arbitrary-width CNFs and verifiers with a designated
input prefix. The gate construction retains the original input order. -/
@[expose] public section
namespace ProjectedCensusFV2Original
open ProjectedCensusFV8 ProjectedCensusFV8C ProjectedCensusFV8D
open ProjectedCensusFV8F ProjectedCensusFV8G ProjectedCensusFV2Masks

def clauseExpr : Clause → Expr
  | [] => .const false
  | (i,b)::ls => orE (xorE (.input i) (.const (!b))) (clauseExpr ls)

def formula : CNF → Expr
  | [] => .const true
  | c::cs => andE (clauseExpr c) (formula cs)

theorem clause_eval (r : ℕ → Bool) (c : Clause) :
    eval r (clauseExpr c) = true ↔ clauseSat r c := by
  induction c with
  | nil => simp [clauseExpr,eval,clauseSat]
  | cons l ls ih =>
    rcases l with ⟨i,b⟩
    rw [clauseExpr,eval_or,eval_xor,Bool.or_eq_true,ih]
    cases b <;> cases h : r i <;> simp [eval,clauseSat,h]

theorem formula_eval (r : ℕ → Bool) (cs : CNF) :
    eval r (formula cs) = true ↔ cnfSat r cs := by
  induction cs with
  | nil => simp [formula,eval,cnfSat]
  | cons c cs ih => rw [formula,eval_and,Bool.and_eq_true,clause_eval,ih,cnfSat]

theorem clause_bound (n : ℕ) (c : Clause) (h : ∀ l ∈ c, l.1 < n) :
    bounded n (clauseExpr c) ∧ size (clauseExpr c) = 4*c.length+1 := by
  induction c with
  | nil => exact ⟨trivial,rfl⟩
  | cons l ls ih =>
    obtain ⟨h1,h2⟩ := ih (fun a ha => h a (by simp [ha]))
    refine ⟨⟨⟨h l (by simp),trivial⟩,h1⟩,?_⟩
    simp only [clauseExpr,orE,xorE,size,List.length_cons]
    omega

theorem formula_bound (n : ℕ) (cs : CNF) (h : indexed n cs) :
    bounded n (formula cs) ∧ size (formula cs) ≤ 4*(encodeClauses cs).length+1 := by
  induction cs with
  | nil => exact ⟨trivial,by simp [formula,size,encodeClauses]⟩
  | cons c cs ih =>
    obtain ⟨h1,h2⟩ := ih (fun a ha => h a (by simp [ha]))
    obtain ⟨b1,b2⟩ := clause_bound n c (h c (by simp))
    refine ⟨⟨b1,h1⟩,?_⟩
    simp only [formula,andE,size,encodeClauses,encodeNat,List.length_append,List.length_replicate,
      List.length_singleton]
    omega

def verifier (n : ℕ) (cs : CNF) (h : indexed n cs) : Verifier where
  n := n
  gs := compile n (formula cs)
  o := n + (compile n (formula cs)).length - 1
  hw := compile_valid _ _ (formula_bound n cs h).1
  ho := by rw [compile_length]; have := size_pos (formula cs); omega

theorem accept_iff (n : ℕ) (cs : CNF) (h : indexed n cs) (w : List Bool) :
    let s := verifier n cs h
    Accept s.n s.o s.gs w ↔ w.length = n ∧ cnfSat (readWire w) cs := by
  simp only [verifier, Accept]
  apply and_congr_right
  intro len
  subst n
  rw [compile_eval w _ (formula_bound _ _ h).1, formula_eval]

theorem prefix_agrees (w : List Bool) (d : ℕ) : agrees (readWire w) (w.take d) := by
  intro i hi
  rw [List.length_take] at hi
  simp [readWire,show i < d by omega]

theorem agree_take (w z : List Bool) (r : ℕ → Bool) (hw : agrees r w)
    (hz : agrees r z) (hle : z.length ≤ w.length) : w.take z.length = z := by
  apply List.ext_getElem
  · rw [List.length_take,Nat.min_eq_left hle]
  intro i _ hi
  have e := (hw i (hi.trans_le hle)).symm.trans (hz i hi)
  simpa [readWire,List.getElem?_eq_getElem (hi.trans_le hle),List.getElem?_eq_getElem hi] using e

theorem projected (n d : ℕ) (hd : d ≤ n) (cs : CNF) (h : indexed n cs) (z : List Bool) :
    feasible (verifier n cs h) d z ↔ Out cs d z := by
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨hl,hs⟩ := (accept_iff n cs h w).mp hw
    exact ⟨by rw [List.length_take,hl,Nat.min_eq_left hd],readWire w,prefix_agrees w d,hs⟩
  · rintro ⟨hl,r,hz,hs⟩
    let w := baseList n r
    have len : w.length = n := base_list_length _ _
    have hw : agrees r w := base_list_agrees _ _
    refine ⟨w,(accept_iff n cs h w).mpr ⟨len,?_⟩,?_⟩
    · rw [← formula_eval, ← eval_congr _ n r (readWire w) (formula_bound n cs h).1
        (fun i hi => hw i (by omega)),formula_eval]
      exact hs
    · rw [← hl]
      exact agree_take w z r hw hz (by omega)

def extent (cs : CNF) (d : ℕ) :=
  ((cs.flatMap (fun c => c.map (fun l => l.1+1))).foldr max d)

theorem extent_spec (cs : CNF) (d : ℕ) : d ≤ extent cs d ∧ indexed (extent cs d) cs := by
  have bound (xs : List ℕ) : d ≤ xs.foldr max d ∧ ∀ x ∈ xs, x ≤ xs.foldr max d := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      rw [List.foldr_cons]
      refine ⟨le_max_of_le_right ih.1,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|h
      · exact le_max_left _ _
      · exact le_max_of_le_right (ih.2 y h)
  exact ⟨(bound _).1,fun c hc l hl =>
    (bound _).2 (l.1+1) (List.mem_flatMap.mpr ⟨c,hc,List.mem_map.mpr ⟨l,hl,rfl⟩⟩)⟩

abbrev CircuitList := Verifier → ℕ → List (List Bool)

def Covers (E : CircuitList) : Prop :=
  ∀ s d, d ≤ s.n → ∀ z, feasible s d z → (∀ x, feasible s d x → x = z) → z ∈ E s d

def toCNF (E : CircuitList) : Enumerator :=
  fun cs d => E (verifier (extent cs d) cs (extent_spec cs d).2) d

theorem coverage (E : CircuitList) (he : Covers E) : SingletonCoverage (toCNF E) := by
  intro cs d z hz hu
  have hh := extent_spec cs d
  have bridge := projected _ d hh.1 cs hh.2
  exact he _ d hh.1 z ((bridge z).mpr hz) (fun x hx => hu x ((bridge x).mp hx))


def budget (s : List Bool) := 4*s.length+1

theorem initial_bound (n : ℕ) (cs : CNF) (h : indexed n cs) :
    let s := verifier n cs h
    s.n ≤ (encodeCNF n cs).length ∧ s.gs.length ≤ budget (encodeCNF n cs) := by
  have hs := (formula_bound n cs h).2
  simp only [verifier,compile_length,budget,encodeCNF,encodeNat,List.length_append,
    List.length_replicate,List.length_singleton]
  omega

def checked (s : List Bool) : Option Verifier := do
  let (n,cs) ← parseFormula s
  if encodeCNF n cs = s then
    if h : indexed n cs then some (verifier n cs h) else none
  else none

def ValidWitness (s w : List Bool) : Prop :=
  ∃ n cs, encodeCNF n cs = s ∧ indexed n cs ∧ w.length = n ∧ cnfSat (readWire w) cs

theorem checked_sound (s : List Bool) (v : Verifier) (hv : checked s = some v) :
    v.n ≤ s.length ∧ v.gs.length ≤ budget s ∧
    ∀ w, Accept v.n v.o v.gs w → ValidWitness s w := by
  unfold checked at hv
  cases hp : parseFormula s with
  | none => simp [hp] at hv
  | some nc =>
    rcases nc with ⟨n,cs⟩
    by_cases he : encodeCNF n cs = s
    · by_cases h : indexed n cs
      · simp [hp,he,h] at hv
        subst v
        subst s
        have hb := initial_bound n cs h
        exact ⟨hb.1,hb.2,fun w hw => ⟨n,cs,rfl,h,(accept_iff n cs h w).mp hw⟩⟩
      · simp [hp,he,h] at hv
    · simp [hp,he] at hv

theorem checked_complete (s : List Bool) (hs : SAT s) :
    ∃ v, checked s = some v ∧ VSat v := by
  obtain ⟨n,cs,hp,rfl,h,r,hr⟩ := hs
  refine ⟨verifier n cs h,by simp [checked,hp,h],?_⟩
  obtain ⟨w,hw,_⟩ := (projected n 0 (Nat.zero_le _) cs h []).mpr
    ⟨rfl,r,by simp [agrees],hr⟩
  exact ⟨w,hw⟩

theorem witness_sat (s w : List Bool) (hw : ValidWitness s w) : SAT s := by
  obtain ⟨n,cs,rfl,h,_,hr⟩ := hw
  exact ⟨n,cs,formula_roundtrip _ _,rfl,h,readWire w,hr⟩



open ProjectedCensusFV2Bounded

def reconstruct (E : CircuitList) (s : List Bool) (p B D : ℕ)
    (P : BoundedProjectionData (budget s) p B D) (I : InverseData p P.family) :=
  (checked s).bind (boundedSearch (toCNF E) p B D P I)

theorem reconstruction (E : CircuitList) (he : Covers E) (s : List Bool) (p B D : ℕ)
    (P : BoundedProjectionData (budget s) p B D) (I : InverseData p P.family)
    (hp : 0 < p) (hD : 0 < D) (hd : D ≤ 2^p) :
    (∀ w, reconstruct E s p B D P I = some w → ValidWitness s w ∧ w.length ≤ s.length) ∧
    (reconstruct E s p B D P I = none ↔ ¬ SAT s) := by
  have spec (v : Verifier) (hv : checked s = some v) :=
    bounded_conditional_search (toCNF E) (coverage E he) p B D P I hp hD hd v
      ((checked_sound s v hv).1.trans (by unfold budget; omega))
  have sound : ∀ w, reconstruct E s p B D P I = some w →
      ValidWitness s w ∧ w.length ≤ s.length := by
    intro w hw
    obtain ⟨v,hv,hw'⟩ := Option.bind_eq_some_iff.mp hw
    have ha := (spec v hv).1 w hw'
    have ok := checked_sound s v hv
    exact ⟨ok.2.2 w ha,ha.1.trans_le ok.1⟩
  refine ⟨sound,?_⟩
  constructor
  · intro hn hs
    obtain ⟨v,hv,hvs⟩ := checked_complete s hs
    obtain ⟨w,hw⟩ := (spec v hv).2.mp hvs
    simp [reconstruct,hv,hw] at hn
  · intro hn
    cases h : reconstruct E s p B D P I with
    | none => rfl
    | some w => exact (hn (witness_sat s w (sound w h).1)).elim

end ProjectedCensusFV2Original

#print axioms ProjectedCensusFV2Original.clause_eval
#print axioms ProjectedCensusFV2Original.formula_eval
#print axioms ProjectedCensusFV2Original.clause_bound
#print axioms ProjectedCensusFV2Original.formula_bound
#print axioms ProjectedCensusFV2Original.accept_iff
#print axioms ProjectedCensusFV2Original.prefix_agrees
#print axioms ProjectedCensusFV2Original.agree_take
#print axioms ProjectedCensusFV2Original.projected
#print axioms ProjectedCensusFV2Original.extent_spec
#print axioms ProjectedCensusFV2Original.coverage
#print axioms ProjectedCensusFV2Original.initial_bound
#print axioms ProjectedCensusFV2Original.checked_sound
#print axioms ProjectedCensusFV2Original.checked_complete
#print axioms ProjectedCensusFV2Original.witness_sat
#print axioms ProjectedCensusFV2Original.reconstruction
