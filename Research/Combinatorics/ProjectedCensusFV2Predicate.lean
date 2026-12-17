module
public import Research.Combinatorics.ProjectedCensusFV2Affine

@[expose] public section
namespace ProjectedCensusFV2Predicate
open ProjectedCensusFV8 ProjectedCensusFV8B ProjectedCensusFV8C ProjectedCensusFV8D
open ProjectedCensusFV8E ProjectedCensusFV8F ProjectedCensusFV8G
open ProjectedCensusFV2Masks ProjectedCensusFV2Comparator ProjectedCensusFV2Short

def encode (s : Verifier) (e : Expr) :=
  encodeCNF (s.n+s.gs.length+size e)
    (attachGuard (s.n+s.gs.length) (circuitCNF s.n s.o s.gs) e)

def envelopeFor (s : Verifier) (m : ℕ) :=
  let n := s.n+s.gs.length+m
  n+2+(4*s.gs.length+1+4*m+1)*(5+3*(n+2))

theorem encode_spec (s : Verifier) (e : Expr) (he : bounded s.n e) (m : ℕ) (hm : size e ≤ m) :
    (encode s e).length ≤ envelopeFor s m ∧
    (SAT (encode s e) ↔ ∃ w, Accept s.n s.o s.gs w ∧ eval (readWire w) e = true) := by
  have base := circuit_cnf_bounded _ _ _ s.hw s.ho
  have be := bounded_mono e he (Nat.le_add_right _ s.gs.length)
  have hb := attach_guard_bounded _ _ e base be
  constructor
  · have h := attach_guard_size (s.n+s.gs.length) (circuitCNF s.n s.o s.gs) e
    have hc := circuit_clause_bound s.n s.o s.gs
    apply (cnf_encoding_bound _ _ hb).trans
    exact Nat.add_le_add (by omega) (Nat.mul_le_mul (by omega) (by omega))
  unfold SAT encode
  rw [formula_roundtrip]
  have hs := guard_sat _ _ _ base be
  constructor
  · rintro ⟨n,cs,eq,_,_,valid⟩
    cases eq
    obtain ⟨r,hf,hg⟩ := hs.mp valid
    refine ⟨_,local_accept _ _ _ _ s.hw s.ho hf,?_⟩
    exact (eval_congr e s.n _ r he (fun j hj => by simpa using bits_read r 0 s.n j hj)).trans hg
  · rintro ⟨w,⟨hl,ha⟩,hg⟩
    refine ⟨_,_,rfl,rfl,fun c hc => (hb c hc).2,hs.mpr ?_⟩
    obtain ⟨r,ag,hf⟩ := (circuit_cnf_projected w s.gs s.o (by rw [hl]; exact s.hw)
      (by rw [hl]; exact s.ho)).mpr ha
    rw [hl] at hf
    exact ⟨r,hf,(eval_congr e s.n _ _ he (fun j hj => ag j (by omega))).trans hg⟩

def matchExpr (n : ℕ) (x : Word) : Expr :=
  if x.length ≤ n then ProjectedCensusFV8C.guard 0 x else .const false

theorem match_spec (w x : Word) :
    eval (readWire w) (matchExpr w.length x) = true ↔ w.take x.length = x := by
  have aux (i : ℕ) (l : Word) (h : i+l.length ≤ w.length) :
      codeMatches (readWire w) i l = true ↔ (w.drop i).take l.length = l := by
    induction l generalizing i with
    | nil => simp [codeMatches]
    | cons y ys ih =>
      simp only [List.length_cons] at h
      have lt : i < w.length := by omega
      rw [codeMatches,Bool.and_eq_true,beq_iff_eq,ih (i+1) (by omega),List.length_cons,
        List.drop_eq_getElem_cons lt,List.take_succ_cons,List.cons.injEq]
      simp [readWire,lt]
  unfold matchExpr
  split
  next le => rw [guard_eval,aux 0 x (by omega),List.drop_zero]
  next gt =>
    simp only [eval,Bool.false_eq_true,false_iff]
    intro h
    have := congrArg List.length h
    rw [List.length_take] at this
    omega

def select (n : ℕ) (G : Group) (f : ℕ → Bool) : Expr :=
  ((List.range G.length).filter f).foldr
    (fun i e => orE (matchExpr n (G[i]?.getD [])) e) (.const false)

theorem select_spec (n : ℕ) (G : Group) (f : ℕ → Bool) :
    bounded n (select n G f) ∧ size (select n G f) ≤ G.length*(4*n+2)+1 ∧
    ∀ w : Word, w.length = n → (eval (readWire w) (select n G f) = true ↔
      ∃ i, ∃ h : i < G.length, f i = true ∧ w.take G[i].length = G[i]) := by
  let fold := fun xs : List ℕ => xs.foldr
    (fun i e => orE (matchExpr n (G[i]?.getD [])) e) (.const false)
  have aux (xs : List ℕ) :
      bounded n (fold xs) ∧ size (fold xs) ≤ xs.length*(4*n+2)+1 ∧
      ∀ w : Word, w.length = n → (eval (readWire w) (fold xs) = true ↔
        ∃ i ∈ xs, w.take (G[i]?.getD []).length = G[i]?.getD []) := by
    induction xs with
    | nil => simp [fold,bounded,size,eval]
    | cons i xs ih =>
      let x := G[i]?.getD []
      change bounded n (orE (matchExpr n x) (fold xs)) ∧ _
      refine ⟨⟨?_,ih.1⟩,?_,?_⟩
      · unfold matchExpr
        split
        · exact guard_bounded n 0 _ (by omega)
        · trivial
      · have h := ih.2.1
        change size (matchExpr n x) + size (fold xs) + 1 ≤ _
        rw [List.length_cons,Nat.succ_mul]
        unfold matchExpr
        split <;> simp only [guard_size,size] <;> omega
      · intro w hw
        change eval _ (orE (matchExpr n x) (fold xs)) = true ↔ _
        rw [eval_or,Bool.or_eq_true,ih.2.2 w hw,← hw,match_spec]
        simp [x]
  obtain ⟨a,b,c⟩ := aux ((List.range G.length).filter f)
  refine ⟨a,b.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _
    ((List.length_filter_le _ _).trans_eq List.length_range)) _),?_⟩
  intro w hw
  change eval _ (fold _) = true ↔ _
  rw [c w hw]
  simp only [List.mem_filter,List.mem_range]
  exact exists_congr fun i => by
    by_cases h : i < G.length <;> simp [h]

end ProjectedCensusFV2Predicate

#print axioms ProjectedCensusFV2Predicate.encode
#print axioms ProjectedCensusFV2Predicate.envelopeFor
#print axioms ProjectedCensusFV2Predicate.encode_spec
#print axioms ProjectedCensusFV2Predicate.matchExpr
#print axioms ProjectedCensusFV2Predicate.match_spec
#print axioms ProjectedCensusFV2Predicate.select
#print axioms ProjectedCensusFV2Predicate.select_spec
