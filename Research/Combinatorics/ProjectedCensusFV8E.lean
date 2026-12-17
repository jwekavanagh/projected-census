module
public import Research.Combinatorics.ProjectedCensusFV8D

/-! FV8-E: explicit finite census records, shifted CNF copies, guard attachment,
    table indexing and a fuel-bounded reduction loop. No complexity collapse. -/
@[expose] public section
namespace ProjectedCensusFV8E
open ProjectedCensusFV8 ProjectedCensusFV8B ProjectedCensusFV8C ProjectedCensusFV8D

-- Finite census semantics. These sets are specification objects, not an
-- instruction to enumerate the exponentially large satisfying set.
def census (S T : Finset Nat) (D : Nat) : Prop := T.card = D ∧ T ⊆ S

theorem census_unique (S T : Finset Nat) (D : Nat) (hs : S.card = D)
    (ht : census S T D) : T = S := by
  apply Finset.eq_of_subset_of_card_le ht.2
  rw [hs, ht.1]

def labelPrefix (S : Finset Nat) (c : Nat) : Finset Nat := S.filter (fun y => y < c)

theorem prefix_zero (S : Finset Nat) : labelPrefix S 0 = ∅ := by
  ext x
  simp [labelPrefix]

theorem prefix_full (S : Finset Nat) (K : Nat) (h : ∀ x ∈ S, x < K) : labelPrefix S K = S := by
  ext x
  simp only [labelPrefix, Finset.mem_filter]
  exact ⟨fun hx => hx.1, fun hx => ⟨hx, h x hx⟩⟩

theorem prefix_step (S : Finset Nat) (c : Nat) :
    (labelPrefix S (c+1)).card ≤ (labelPrefix S c).card+1 := by
  have hsub : labelPrefix S (c+1) ⊆ insert c (labelPrefix S c) := by
    intro x hx
    obtain ⟨hm,hl⟩ := Finset.mem_filter.mp hx
    apply Finset.mem_insert.mpr
    by_cases he : x=c
    · exact Or.inl he
    · exact Or.inr (Finset.mem_filter.mpr ⟨hm,by omega⟩)
  have hn : c ∉ labelPrefix S c := by simp [labelPrefix]
  have hc : (insert c (labelPrefix S c)).card = (labelPrefix S c).card+1 := by simp [hn]
  rw [← hc]
  exact Finset.card_le_card hsub

-- A count that increases by at most one cannot skip a target level.
theorem first_level (r : Nat → Nat) (D N : Nat) (hz : r 0 = 0)
    (hstep : ∀ j, r (j+1) ≤ r j+1) (hN : D ≤ r N) :
    ∃ c ≤ N, r c = D := by
  induction N with
  | zero => exact ⟨0,le_rfl,by omega⟩
  | succ n ih =>
    by_cases h : D ≤ r n
    · obtain ⟨c,hc,he⟩ := ih h
      exact ⟨c,by omega,he⟩
    · have ht := hstep n
      exact ⟨n+1,le_rfl,by omega⟩

def occupied (S : Finset Nat) (pi : Nat → Nat) : Finset Nat := S.image pi

def largeCensus (S : Finset Nat) (pi : Nat → Nat) (c D : Nat) (T : Finset Nat) : Prop :=
  T.card = D ∧ ∀ y ∈ T, y < c ∧ ∃ x ∈ S, pi x = y

theorem large_iff_subset (S : Finset Nat) (pi : Nat → Nat) (c D : Nat) (T : Finset Nat) :
    largeCensus S pi c D T ↔ census (labelPrefix (occupied S pi) c) T D := by
  constructor
  · rintro ⟨hc,h⟩
    refine ⟨hc,?_⟩
    intro y hy
    obtain ⟨hl,hw⟩ := h y hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr hw,hl⟩
  · rintro ⟨hc,h⟩
    refine ⟨hc,?_⟩
    intro y hy
    obtain ⟨hm,hl⟩ := Finset.mem_filter.mp (h hy)
    exact ⟨hl,Finset.mem_image.mp hm⟩

theorem critical_cutoff (S : Finset Nat) (pi : Nat → Nat) (K D : Nat)
    (hpos : 0 < D) (hrange : ∀ y ∈ occupied S pi, y < K)
    (hcount : D ≤ (occupied S pi).card) :
    ∃ c, 0 < c ∧ c ≤ K ∧ ∃ T, largeCensus S pi c D T ∧
       ∀ U, largeCensus S pi c D U → U = T := by
  let L := occupied S pi
  let r := fun c => (labelPrefix L c).card
  have hz : r 0=0 := by simp [r,prefix_zero]
  have hK : D ≤ r K := by
    change D ≤ (labelPrefix L K).card
    rw [prefix_full L K hrange]
    exact hcount
  obtain ⟨c,hc,he⟩ := first_level r D K hz (prefix_step L) hK
  have hp : 0 < c := by
    by_contra hn
    have h0 : c=0 := by omega
    rw [h0,hz] at he
    omega
  refine ⟨c,hp,hc,labelPrefix L c,?_,?_⟩
  · exact (large_iff_subset S pi c D _).mpr ⟨he,fun _ hm => hm⟩
  · intro U hU
    exact census_unique _ _ D he ((large_iff_subset S pi c D U).mp hU)

-- Reply parsing checks only cardinality, distinctness and range; it deliberately
-- does not assume the occupancy of any reply returned off promise.
def recordOK (D c : Nat) (xs : List Nat) : Bool :=
  decide (xs.length = D) && decide (xs.toFinset.card = D) && xs.all (fun y => decide (y < c))

theorem recordOK_spec (D c : Nat) (xs : List Nat) : recordOK D c xs = true ↔
    xs.length = D ∧ xs.toFinset.card = D ∧ ∀ y ∈ xs, y < c := by
  simp [recordOK, Bool.and_eq_true, List.all_eq_true, and_assoc]

def retainRecords (D c : Nat) (replies : List (List Nat)) : List (Finset Nat) :=
  (replies.filter (recordOK D c)).map List.toFinset

theorem retain_valid (D c : Nat) (replies : List (List Nat)) (T : Finset Nat)
    (h : T ∈ retainRecords D c replies) : T.card = D ∧ ∀ y ∈ T, y < c := by
  obtain ⟨xs,hxs,rfl⟩ := List.mem_map.mp h
  obtain ⟨_,hok⟩ := List.mem_filter.mp hxs
  obtain ⟨_,hc,hr⟩ := (recordOK_spec D c xs).mp hok
  exact ⟨hc,fun y hy => hr y (by simpa using hy)⟩

theorem retain_complete (D c : Nat) (replies : List (List Nat)) (xs : List Nat)
    (hm : xs ∈ replies) (hok : recordOK D c xs = true) :
    xs.toFinset ∈ retainRecords D c replies := by
  exact List.mem_map.mpr ⟨xs,List.mem_filter.mpr ⟨hm,hok⟩,rfl⟩

theorem hit_occupied (S : Finset Nat) (pi : Nat → Nat) (c D : Nat)
    (records : List (Finset Nat)) (selected T : Finset Nat)
    (ht : T ∈ records) (htrue : largeCensus S pi c D T)
    (hhit : ∀ U ∈ records, ∃ y ∈ selected, y ∈ U) :
    ∃ x ∈ S, pi x ∈ selected := by
  obtain ⟨y,hy,hyT⟩ := hhit T ht
  obtain ⟨_,x,hx,he⟩ := htrue.2 y hyT
  refine ⟨x,hx,?_⟩
  rw [he]
  exact hy

-- Executable scan of arbitrary candidates; no trust in off-promise output.
def firstAccepted {α : Type} (A : α → Bool) : List α → Option α
  | [] => none
  | x::xs => if A x then some x else firstAccepted A xs

theorem firstAccepted_sound {α : Type} (A : α → Bool) (xs : List α) (x : α)
    (h : firstAccepted A xs = some x) : x ∈ xs ∧ A x=true := by
  induction xs with
  | nil => simp [firstAccepted] at h
  | cons y ys ih =>
    cases hy : A y with
    | false =>
      obtain ⟨hm,ha⟩ := ih (by simpa [firstAccepted,hy] using h)
      exact ⟨List.mem_cons_of_mem _ hm,ha⟩
    | true =>
      have he : y=x := by simpa [firstAccepted,hy] using h
      subst x
      exact ⟨by simp,hy⟩

theorem firstAccepted_none {α : Type} (A : α → Bool) (xs : List α) :
    firstAccepted A xs = none ↔ ∀ x ∈ xs, A x ≠ true := by
  induction xs with
  | nil => simp [firstAccepted]
  | cons y ys ih =>
    cases hy : A y <;> simp [firstAccepted,hy,ih]

-- The coverage hypothesis is exactly the guaranteed reply at a true small
-- census, not an assumption about any unpromised reply.
theorem small_failure (S : Finset Nat) (B : Nat) (reply : Nat → List Nat)
    (hcover : ∀ b, 0 < b → b ≤ B → S.card=b → ∀ x ∈ S, x ∈ reply b)
    (hfail : ∀ b, 0 < b → b ≤ B → ∀ x ∈ reply b, x ∉ S) :
    S.card=0 ∨ B < S.card := by
  by_cases h0 : S.card=0
  · exact Or.inl h0
  · right
    by_contra hn
    have hb : S.card ≤ B := by omega
    have hp : 0 < S.card := by omega
    obtain ⟨x,hx⟩ := Finset.card_pos.mp hp
    exact hfail S.card hp hb x (hcover S.card hp hb rfl x hx) hx

-- Assign consecutive codes to supplied affine rows; no matrix inversion here.
def buildTable (b : Nat) : Nat → List (List Row) → List Entry
  | _, [] => []
  | i, rs::tail => ⟨indexCode b i,rs⟩ :: buildTable b (i+1) tail

theorem buildTable_length (b i : Nat) (rows : List (List Row)) :
    (buildTable b i rows).length = rows.length := by
  induction rows generalizing i with
  | nil => rfl
  | cons rs tail ih => simp [buildTable,ih]

theorem buildTable_lookup (b start i : Nat) (rows : List (List Row)) (rs : List Row)
    (h : tableLookup rows i = some rs) :
    tableLookup (buildTable b start rows) i = some ⟨indexCode b (start+i),rs⟩ := by
  induction rows generalizing start i with
  | nil => simp [tableLookup] at h
  | cons r tail ih =>
    cases i with
    | zero =>
      have he : r=rs := by simpa [tableLookup] using h
      subst rs
      simp [buildTable,tableLookup]
    | succ i =>
      have ht := ih (start+1) i (by simpa [tableLookup] using h)
      have he : start+1+i = start+(i+1) := by omega
      simpa [buildTable,tableLookup,he] using ht

theorem buildTable_member (b start : Nat) (rows : List (List Row)) (a : Entry)
    (h : a ∈ buildTable b start rows) :
    ∃ i < rows.length, a.code = indexCode b (start+i) ∧ tableLookup rows i = some a.rows := by
  induction rows generalizing start with
  | nil => simp [buildTable] at h
  | cons r tail ih =>
    change a ∈ (⟨indexCode b start,r⟩ : Entry) :: buildTable b (start+1) tail at h
    rcases List.mem_cons.mp h with he | ht
    · subst a
      exact ⟨0,by simp,by simp,by rfl⟩
    · obtain ⟨i,hi,hcode,hr⟩ := ih (start+1) ht
      refine ⟨i+1,by simpa using Nat.succ_lt_succ hi,?_,hr⟩
      have he : start+1+i=start+(i+1) := by omega
      simpa [he] using hcode

theorem buildTable_unique (b start : Nat) (rows : List (List Row)) (r : Nat → Bool)
    (hcap : start+rows.length ≤ 2^b) (a z : Entry)
    (ha : a ∈ buildTable b start rows) (hz : z ∈ buildTable b start rows)
    (hma : codeMatches r 0 a.code=true) (hmz : codeMatches r 0 z.code=true) : a=z := by
  obtain ⟨i,hi,hci,hri⟩ := buildTable_member b start rows a ha
  obtain ⟨j,hj,hcj,hrj⟩ := buildTable_member b start rows z hz
  rw [hci] at hma
  rw [hcj] at hmz
  have he := matching_indices_unique r b (start+i) (start+j) (by omega) (by omega) hma hmz
  have hij : i=j := by omega
  subst j
  have hc : a.code=z.code := hci.trans hcj.symm
  have hr : a.rows=z.rows := Option.some.inj (hri.symm.trans hrj)
  cases a
  cases z
  simp_all

-- Explicitly copy the existing verifier CNF at disjoint wire offsets.
def shiftClause (k : Nat) (c : Clause) : Clause := c.map (fun l => (k+l.1,l.2))
def shiftCNF (k : Nat) (F : CNF) : CNF := F.map (shiftClause k)

theorem shift_clause_sat (r : Nat → Bool) (k : Nat) (c : Clause) :
    clauseSat r (shiftClause k c) ↔ clauseSat (fun j => r (k+j)) c := by
  constructor
  · rintro ⟨l,hl,h⟩
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hl
    exact ⟨z,hz,h⟩
  · rintro ⟨l,hl,h⟩
    exact ⟨(k+l.1,l.2),List.mem_map.mpr ⟨l,hl,rfl⟩,h⟩

theorem shift_cnf_sat (r : Nat → Bool) (k : Nat) (F : CNF) :
    cnfSat r (shiftCNF k F) ↔ cnfSat (fun j => r (k+j)) F := by
  induction F with
  | nil => rfl
  | cons c cs ih =>
    change (clauseSat r (shiftClause k c) ∧ cnfSat r (shiftCNF k cs)) ↔ _
    rw [shift_clause_sat,ih]
    rfl

def copyCNF (F : CNF) (span : Nat) : Nat → Nat → CNF
  | 0, _ => []
  | b+1, k => shiftCNF k F ++ copyCNF F span b (k+span)

theorem copy_cnf_sat (r : Nat → Bool) (F : CNF) (span b k : Nat) :
    cnfSat r (copyCNF F span b k) ↔
    ∀ i < b, cnfSat (fun j => r (k+i*span+j)) F := by
  induction b generalizing k with
  | zero => simp [copyCNF,cnfSat]
  | succ b ih =>
    rw [copyCNF,cnf_append,shift_cnf_sat,ih]
    constructor
    · rintro ⟨h0,ht⟩ i hi
      cases i with
      | zero => simpa using h0
      | succ i =>
        have h := ht i (by omega)
        have he : k+span+i*span=k+(i+1)*span := by ring
        simpa only [he] using h
    · intro h
      refine ⟨?_,?_⟩
      · simpa using h 0 (by omega)
      · intro i hi
        have ht := h (i+1) (by omega)
        have he : k+span+i*span=k+(i+1)*span := by ring
        simpa only [he] using ht

theorem copy_cnf_length (F : CNF) (span b k : Nat) :
    (copyCNF F span b k).length = b*F.length := by
  induction b generalizing k with
  | zero => simp [copyCNF]
  | succ b ih => simp [copyCNF,shiftCNF,ih,Nat.succ_mul,Nat.add_comm]

theorem copy_cnf_bounded (F : CNF) (span b k : Nat) (h : boundedCNF span F) :
    boundedCNF (k+b*span) (copyCNF F span b k) := by
  induction b generalizing k with
  | zero => simp [copyCNF,boundedCNF]
  | succ b ih =>
    intro c hc
    simp only [copyCNF,List.mem_append] at hc
    rcases hc with hc | hc
    · obtain ⟨cl,hcl,rfl⟩ := List.mem_map.mp hc
      obtain ⟨hlen,hl⟩ := h cl hcl
      refine ⟨by simpa [shiftClause] using hlen,?_⟩
      intro l hm
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hm
      have hlt := hl z hz
      rw [Nat.succ_mul]
      omega
    · have ht := ih (k+span) c hc
      have he : k+span+b*span=k+(b+1)*span := by ring
      simpa only [he] using ht

-- Link each verifier copy to its own input and internal-wire assignment.
theorem local_cnf_correct (r : Nat → Bool) (w : List Bool) (gs : List Gate) (o : Nat)
    (hw : wellFormed w.length gs) (ha : agrees r w) :
    cnfSat r (circuitCNF w.length o gs) ↔ agrees r (run w gs) ∧ r o=true := by
  rw [circuitCNF,cnf_append,gates_cnf_correct r w gs hw ha]
  simp [cnfSat,clauseSat]

theorem cnf_agrees (r : Nat → Bool) (w : List Bool) (F : CNF)
    (ha : agrees r w) (hb : boundedCNF w.length F) :
    cnfSat r F ↔ cnfSat (readWire w) F := by
  induction F with
  | nil => rfl
  | cons c cs ih =>
    have hcl : clauseSat r c ↔ clauseSat (readWire w) c := by
      constructor
      · rintro ⟨l,hl,he⟩
        exact ⟨l,hl,(ha _ ((hb c (by simp)).2 l hl)).symm.trans he⟩
      · rintro ⟨l,hl,he⟩
        exact ⟨l,hl,(ha _ ((hb c (by simp)).2 l hl)).trans he⟩
    have ht : boundedCNF w.length cs := fun z hz => hb z (List.mem_cons_of_mem _ hz)
    change (clauseSat r c ∧ cnfSat r cs) ↔ (clauseSat (readWire w) c ∧ cnfSat (readWire w) cs)
    rw [hcl,ih ht]

-- Append a compiled guard, retaining the base CNF without duplicating it.
def attachGuard (n : Nat) (F : CNF) (e : Expr) : CNF :=
  F ++ circuitCNF n (n+(compile n e).length-1) (compile n e)

theorem attach_guard_projected (w : List Bool) (F : CNF) (e : Expr)
    (hb : boundedCNF w.length F) (he : bounded w.length e) :
    (∃ r : Nat → Bool, agrees r w ∧ cnfSat r (attachGuard w.length F e)) ↔
    cnfSat (readWire w) F ∧ eval (readWire w) e=true := by
  let G := compile w.length e
  let o := w.length+G.length-1
  have hw : wellFormed w.length G := compile_valid _ _ he
  have hp : 0 < G.length := by dsimp [G]; rw [compile_length]; exact size_pos e
  have ho : o < w.length+G.length := by dsimp [o]; omega
  have hproj := circuit_cnf_projected w G o hw ho
  have hv : readWire (run w G) o = eval (readWire w) e := compile_eval w e he
  rw [hv] at hproj
  constructor
  · rintro ⟨r,ha,hc⟩
    obtain ⟨hf,hg⟩ := (cnf_append r F (circuitCNF w.length o G)).mp hc
    exact ⟨(cnf_agrees r w F ha hb).mp hf,hproj.mp ⟨r,ha,hg⟩⟩
  · rintro ⟨hf,hv'⟩
    obtain ⟨r,ha,hg⟩ := hproj.mpr hv'
    exact ⟨r,ha,(cnf_append r F (circuitCNF w.length o G)).mpr ⟨(cnf_agrees r w F ha hb).mpr hf,hg⟩⟩

theorem attach_guard_size (n : Nat) (F : CNF) (e : Expr) :
    (attachGuard n F e).length ≤ F.length+4*size e+1 := by
  have h := circuit_clause_bound n (n+(compile n e).length-1) (compile n e)
  simp only [attachGuard,List.length_append,compile_length]
  simp only [compile_length] at h
  omega

-- A concrete census skeleton: p projected prefix variables, b disjoint copies
-- of A, and a supplied guard on those variables (sorting/projection constraints).
def censusQuery (p b n o : Nat) (gs : List Gate) (e : Expr) : CNF :=
  attachGuard (p+b*(n+gs.length)) (copyCNF (circuitCNF n o gs) (n+gs.length) b p) e

theorem census_query_projected (p b n o : Nat) (gs : List Gate) (e : Expr) (w : List Bool)
    (hl : w.length = p+b*(n+gs.length)) (hw : wellFormed n gs) (ho : o < n+gs.length)
    (he : bounded w.length e) :
    (∃ r : Nat → Bool, agrees r w ∧ cnfSat r (censusQuery p b n o gs e)) ↔
    (∀ i < b, cnfSat (fun j => readWire w (p+i*(n+gs.length)+j)) (circuitCNF n o gs)) ∧
      eval (readWire w) e=true := by
  let F := copyCNF (circuitCNF n o gs) (n+gs.length) b p
  have hb : boundedCNF w.length F := by
    rw [hl]
    exact copy_cnf_bounded _ _ _ _ (circuit_cnf_bounded n o gs hw ho)
  have h := attach_guard_projected w F e hb he
  rw [hl] at h
  change (∃ r : Nat → Bool, agrees r w ∧ cnfSat r (censusQuery p b n o gs e)) ↔
    cnfSat (readWire w) (copyCNF (circuitCNF n o gs) (n+gs.length) b p) ∧ eval (readWire w) e=true at h
  rw [copy_cnf_sat] at h
  exact h

theorem census_query_clause_bound (p b n o : Nat) (gs : List Gate) (e : Expr) :
    (censusQuery p b n o gs e).length ≤ b*(4*gs.length+1)+4*size e+1 := by
  have h := attach_guard_size (p+b*(n+gs.length)) (copyCNF (circuitCNF n o gs) (n+gs.length) b p) e
  rw [copy_cnf_length] at h
  have hc := Nat.mul_le_mul_left b (circuit_clause_bound n o gs)
  exact le_trans h (by omega)

theorem attach_guard_bounded (n : Nat) (F : CNF) (e : Expr)
    (hb : boundedCNF n F) (he : bounded n e) :
    boundedCNF (n+size e) (attachGuard n F e) := by
  have hp : 0 < (compile n e).length := by rw [compile_length]; exact size_pos e
  have ho : n+(compile n e).length-1 < n+(compile n e).length := by omega
  have hg := circuit_cnf_bounded n _ (compile n e) (compile_valid n e he) ho
  intro c hc
  simp only [attachGuard,List.mem_append] at hc
  rcases hc with hf | ht
  · obtain ⟨hw,hi⟩ := hb c hf
    exact ⟨hw,fun l hl => lt_of_lt_of_le (hi l hl) (by omega)⟩
  · obtain ⟨hw,hi⟩ := hg c ht
    refine ⟨hw,fun l hl => ?_⟩
    simpa only [compile_length] using hi l hl

theorem census_query_encoding_bound (p b n o : Nat) (gs : List Gate) (e : Expr)
    (hw : wellFormed n gs) (ho : o < n+gs.length)
    (he : bounded (p+b*(n+gs.length)) e) :
    let N := p+b*(n+gs.length)+size e
    (encodeCNF N (censusQuery p b n o gs e)).length ≤
      N+2+(b*(4*gs.length+1)+4*size e+1)*(5+3*(N+2)) := by
  dsimp only
  have hb : boundedCNF (p+b*(n+gs.length)) (copyCNF (circuitCNF n o gs) (n+gs.length) b p) :=
    copy_cnf_bounded _ _ _ _ (circuit_cnf_bounded n o gs hw ho)
  have hc : boundedCNF (p+b*(n+gs.length)+size e) (censusQuery p b n o gs e) :=
    attach_guard_bounded _ _ e hb he
  have h := cnf_encoding_bound _ _ hc
  have hm := Nat.mul_le_mul_right (5+3*(p+b*(n+gs.length)+size e+2))
    (census_query_clause_bound p b n o gs e)
  omega

-- Explicit lexicographic comparison of a supplied most-significant-first
-- wire-pair list. The tail expression appears exactly once.
def notE (x : Expr) := xorE x (.const true)

def lexGuard : List (Nat × Nat) → Expr
  | [] => .const false
  | (i,j)::ps => orE (andE (notE (.input i)) (.input j))
      (andE (notE (xorE (.input i) (.input j))) (lexGuard ps))

def lexLess (r : Nat → Bool) : List (Nat × Nat) → Bool
  | [] => false
  | (i,j)::ps => if r i = r j then lexLess r ps else !r i && r j

theorem lex_guard_eval (r : Nat → Bool) (ps : List (Nat × Nat)) :
    eval r (lexGuard ps)=lexLess r ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨i,j⟩
    cases hi : r i <;> cases hj : r j <;>
      simp [lexGuard,lexLess,notE,eval_or,eval_and,eval_xor,eval,Gate.eval,ih,hi,hj]

theorem lex_guard_size (ps : List (Nat × Nat)) : size (lexGuard ps)=1+12*ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨i,j⟩
    simp [lexGuard,notE,orE,andE,xorE,size,ih] <;> omega

theorem lex_guard_bounded (n : Nat) (ps : List (Nat × Nat))
    (h : ∀ p ∈ ps, p.1 < n ∧ p.2 < n) : bounded n (lexGuard ps) := by
  induction ps with
  | nil => trivial
  | cons p ps ih =>
    rcases p with ⟨i,j⟩
    obtain ⟨hi,hj⟩ := h (i,j) (by simp)
    have ht := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    simp [lexGuard,notE,orE,andE,xorE,bounded,hi,hj,ht]

-- Executable finite fuel loop. The transition contract must separately be
-- discharged by the full census/decoder construction; no oracle is assumed
-- correct on an unpromised query.
def reduceLoop {σ : Type} (step : σ → Sum Bool σ) : Nat → σ → Option Bool
  | 0, _ => none
  | fuel+1, s => match step s with
    | .inl b => some b
    | .inr t => reduceLoop step fuel t

theorem reduceLoop_correct {σ : Type} (step : σ → Sum Bool σ) (sat : σ → Prop)
    (hstop : ∀ s b, step s = .inl b → (b=true ↔ sat s))
    (hnext : ∀ s t, step s = .inr t → (sat t ↔ sat s))
    (fuel : Nat) (s : σ) (b : Bool) (h : reduceLoop step fuel s = some b) : b=true ↔ sat s := by
  induction fuel generalizing s with
  | zero => simp [reduceLoop] at h
  | succ f ih =>
    cases hs : step s with
    | inl a =>
      have hab : a=b := by simpa [reduceLoop,hs] using h
      subst a
      exact hstop s b hs
    | inr t => exact (ih t (by simpa [reduceLoop,hs] using h)).trans (hnext s t hs)

theorem reduceLoop_terminates {σ : Type} (step : σ → Sum Bool σ) (width : σ → Nat)
    (hnext : ∀ s t, step s = .inr t → width t < width s)
    (fuel : Nat) (s : σ) (h : width s < fuel) : ∃ b, reduceLoop step fuel s = some b := by
  induction fuel generalizing s with
  | zero => omega
  | succ f ih =>
    cases hs : step s with
    | inl b => exact ⟨b,by simp [reduceLoop,hs]⟩
    | inr t =>
      have ht := hnext s t hs
      obtain ⟨b,hb⟩ := ih t (by omega)
      exact ⟨b,by simpa [reduceLoop,hs] using hb⟩

theorem reduceLoop_decides {σ : Type} (step : σ → Sum Bool σ) (width : σ → Nat) (sat : σ → Prop)
    (hstop : ∀ s b, step s = .inl b → (b=true ↔ sat s))
    (hnext : ∀ s t, step s = .inr t → (sat t ↔ sat s) ∧ width t < width s) (s : σ) :
    ∃ b, reduceLoop step (width s+1) s = some b ∧ (b=true ↔ sat s) := by
  obtain ⟨b,hb⟩ := reduceLoop_terminates step width (fun x y h => (hnext x y h).2) (width s + 1) s (Nat.lt_succ_self _)
  exact ⟨b,hb,reduceLoop_correct step sat hstop (fun x y h => (hnext x y h).1) _ s b hb⟩

end ProjectedCensusFV8E

#print axioms ProjectedCensusFV8E.census_unique
#print axioms ProjectedCensusFV8E.prefix_zero
#print axioms ProjectedCensusFV8E.prefix_full
#print axioms ProjectedCensusFV8E.prefix_step
#print axioms ProjectedCensusFV8E.first_level
#print axioms ProjectedCensusFV8E.large_iff_subset
#print axioms ProjectedCensusFV8E.critical_cutoff
#print axioms ProjectedCensusFV8E.recordOK_spec
#print axioms ProjectedCensusFV8E.retain_valid
#print axioms ProjectedCensusFV8E.retain_complete
#print axioms ProjectedCensusFV8E.hit_occupied
#print axioms ProjectedCensusFV8E.firstAccepted_sound
#print axioms ProjectedCensusFV8E.firstAccepted_none
#print axioms ProjectedCensusFV8E.small_failure
#print axioms ProjectedCensusFV8E.buildTable_length
#print axioms ProjectedCensusFV8E.buildTable_lookup
#print axioms ProjectedCensusFV8E.buildTable_member
#print axioms ProjectedCensusFV8E.buildTable_unique
#print axioms ProjectedCensusFV8E.shift_clause_sat
#print axioms ProjectedCensusFV8E.shift_cnf_sat
#print axioms ProjectedCensusFV8E.copy_cnf_sat
#print axioms ProjectedCensusFV8E.copy_cnf_length
#print axioms ProjectedCensusFV8E.copy_cnf_bounded
#print axioms ProjectedCensusFV8E.local_cnf_correct
#print axioms ProjectedCensusFV8E.cnf_agrees
#print axioms ProjectedCensusFV8E.attach_guard_projected
#print axioms ProjectedCensusFV8E.attach_guard_size
#print axioms ProjectedCensusFV8E.census_query_projected
#print axioms ProjectedCensusFV8E.census_query_clause_bound
#print axioms ProjectedCensusFV8E.attach_guard_bounded
#print axioms ProjectedCensusFV8E.census_query_encoding_bound
#print axioms ProjectedCensusFV8E.lex_guard_eval
#print axioms ProjectedCensusFV8E.lex_guard_size
#print axioms ProjectedCensusFV8E.lex_guard_bounded
#print axioms ProjectedCensusFV8E.reduceLoop_correct
#print axioms ProjectedCensusFV8E.reduceLoop_terminates
#print axioms ProjectedCensusFV8E.reduceLoop_decides
