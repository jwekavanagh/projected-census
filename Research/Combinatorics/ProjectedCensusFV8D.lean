module
public import Research.Combinatorics.ProjectedCensusFV8C

/-! FV8-D: fixed-width codes, guarded one-copy composition and explicit CNF.
No claim of a complete census-query compiler or a complexity-class collapse. -/
@[expose] public section
namespace ProjectedCensusFV8D
open ProjectedCensusFV8 ProjectedCensusFV8B ProjectedCensusFV8C

def indexCode : Nat → Nat → List Bool
  | 0, _ => []
  | b+1, i => (i % 2 == 1) :: indexCode b (i / 2)

def codeValue : List Bool → Nat
  | [] => 0
  | x::xs => (if x then 1 else 0) + 2 * codeValue xs

theorem index_width (b i : Nat) : (indexCode b i).length = b := by
  induction b generalizing i with
  | zero => rfl
  | succ b ih => simp [indexCode, ih]

theorem index_roundtrip (b i : Nat) (hi : i < 2^b) : codeValue (indexCode b i) = i := by
  induction b generalizing i with
  | zero =>
    have hz : i = 0 := by simp at hi <;> omega
    subst i
    rfl
  | succ b ih =>
    have hdiv : i/2 < 2^b := by rw [pow_succ] at hi; omega
    simp only [indexCode, codeValue, ih _ hdiv]
    by_cases hm : i%2 = 1
    · simp [hm] <;> omega
    · simp [hm] <;> omega

theorem index_injective (b i j : Nat) (hi : i<2^b) (hj : j<2^b)
    (h : indexCode b i = indexCode b j) : i=j := by
  have h' := congrArg codeValue h
  rw [index_roundtrip b i hi, index_roundtrip b j hj] at h'
  exact h'

theorem matches_unique (r : Nat → Bool) (i : Nat) (a b : List Bool)
    (hl : a.length=b.length) (ha : codeMatches r i a=true)
    (hb : codeMatches r i b=true) : a=b := by
  induction a generalizing i b with
  | nil => cases b <;> simp_all
  | cons x xs ih =>
    cases b with
    | nil => simp at hl
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      simp only [codeMatches, Bool.and_eq_true, beq_iff_eq] at ha hb
      exact congrArg₂ List.cons (ha.1.symm.trans hb.1) (ih _ _ hl ha.2 hb.2)

theorem matching_indices_unique (r : Nat → Bool) (b i j : Nat)
    (hi : i<2^b) (hj : j<2^b)
    (ha : codeMatches r 0 (indexCode b i)=true)
    (hb : codeMatches r 0 (indexCode b j)=true) : i=j := by
  apply index_injective b i j hi hj
  exact matches_unique r 0 _ _ (by simp [index_width]) ha hb

theorem valid_bounded (n : Nat) (xs : List Entry)
    (h : ∀ a ∈ xs, a.code.length ≤ n) : bounded n (validExpr xs) := by
  induction xs with
  | nil => trivial
  | cons a as ih =>
    exact ⟨guard_bounded n 0 _ (by simpa using h a (by simp)),
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))⟩

-- Actual expression compiler output references; first is validity bit.
theorem outputWires_length (n : Nat) (es : List Expr) : (outputWires n es).length=es.length := by
  induction es generalizing n with
  | nil => rfl
  | cons e es ih => simp [outputWires, ih]

def decodedInputs (n : Nat) (v : Expr) (es : List Expr) : List Nat :=
  outputWires (n+(compile n v).length) es

def validWire (n : Nat) (v : Expr) : Nat := n+(compile n v).length-1

def decoder (n : Nat) (v : Expr) (es : List Expr) : List Gate := batch n (v::es)

theorem decoder_values (w : List Bool) (v : Expr) (es : List Expr)
    (h : ∀ e ∈ v::es, bounded w.length e) :
    let u := run w (decoder w.length v es)
    readWire u (validWire w.length v)=eval (readWire w) v ∧
    (decodedInputs w.length v es).map (readWire u)=es.map (eval (readWire w)) := by
  have he := batch_eval w (v::es) h
  change readWire (run w (decoder w.length v es)) (validWire w.length v) ::
    (decodedInputs w.length v es).map (readWire (run w (decoder w.length v es))) =
    eval (readWire w) v :: es.map (eval (readWire w)) at he
  exact List.cons.inj he

theorem decoder_wires (n : Nat) (v : Expr) (es : List Expr) :
    validWire n v < n+(decoder n v es).length ∧
    ∀ i ∈ decodedInputs n v es, i < n+(decoder n v es).length := by
  have h := batch_wires_valid n (v::es)
  change ∀ i ∈ validWire n v :: decodedInputs n v es, i < n+(decoder n v es).length at h
  exact ⟨h _ (by simp), fun i hi => h i (List.mem_cons_of_mem _ hi)⟩

theorem mapped_inputs_related (u : List Bool) (is : List Nat)
    (h : ∀ i ∈ is, i<u.length) :
    Related (wireMap is.length u.length is) (is.map (readWire u)) u := by
  intro i hi
  have hi' : i < is.length := by simpa using hi
  have hm : is[i] ∈ is := List.getElem_mem hi'
  have hw : wireMap is.length u.length is i = is[i] := by
    simp [wireMap, hi', List.getElem?_eq_getElem]
  constructor
  · rw [hw]; exact h _ hm
  · rw [hw]
    simp [readWire, List.getElem?_map, List.getElem?_eq_getElem, hi']

-- Use decoder once, verifier once, and one extra AND gate.
def guardedCore (n : Nat) (v : Expr) (es : List Expr) (gs : List Gate) : List Gate :=
  let d := decoder n v es
  let is := decodedInputs n v es
  d ++ gs.map (fun g => g.rename (wireMap is.length (n+d.length) is))

def guardedGates (n : Nat) (v : Expr) (es : List Expr) (gs : List Gate) (o : Nat) : List Gate :=
  let d := decoder n v es
  let is := decodedInputs n v es
  guardedCore n v es gs ++ [.binary (validWire n v) (wireMap is.length (n+d.length) is o) false false false true]

theorem guarded_length (n : Nat) (v : Expr) (es : List Expr) (gs : List Gate) (o : Nat) :
    (guardedGates n v es gs o).length=(decoder n v es).length+gs.length+1 := by
  simp [guardedGates, guardedCore, Nat.add_assoc]

theorem guarded_valid (n : Nat) (v : Expr) (es : List Expr) (gs : List Gate) (o : Nat)
    (h : ∀ e ∈ v::es, bounded n e) (hw : wellFormed es.length gs) (ho : o<es.length+gs.length) :
    wellFormed n (guardedGates n v es gs o) := by
  let d := decoder n v es
  let is := decodedInputs n v es
  have hl : is.length=es.length := outputWires_length _ _
  have hd : wellFormed n d := batch_valid n (v::es) h
  have hws := decoder_wires n v es
  have hin : ∀ i < is.length, wireMap is.length (n+d.length) is i < n+d.length := by
    intro i hi
    have hm : is[i] ∈ is := List.getElem_mem hi
    simpa [wireMap, hi, List.getElem?_eq_getElem] using hws.2 is[i] hm
  have hc : wellFormed n (guardedCore n v es gs) := by
    unfold guardedCore
    apply compose_valid n is.length d gs is hd
    · simpa [hl] using hw
    · exact hin
  have ho' : o < is.length + gs.length := by simpa [hl] using ho
  have hmap := wireMap_valid is.length (n+d.length) gs.length is hin o ho'
  unfold guardedGates
  apply (wellFormed_append n _ _).mpr
  refine ⟨hc, ?_⟩
  simp only [guardedCore, List.length_append, List.length_map, wellFormed, Gate.valid]
  refine ⟨⟨?_, ?_⟩, trivial⟩
  · change validWire n v < n + (d.length + gs.length)
    have hv : validWire n v < n + d.length := hws.1
    omega
  · change wireMap is.length (n + d.length) is o < n + (d.length + gs.length)
    simpa only [Nat.add_assoc] using hmap

theorem guarded_eval (w : List Bool) (v : Expr) (es : List Expr) (gs : List Gate) (o : Nat)
    (h : ∀ e ∈ v::es, bounded w.length e) (hw : wellFormed es.length gs) (ho : o<es.length+gs.length) :
    readWire (run w (guardedGates w.length v es gs o))
      (w.length+(guardedGates w.length v es gs o).length-1) =
      (eval (readWire w) v && readWire (run (es.map (eval (readWire w))) gs) o) := by
  let n := w.length
  let d := decoder n v es
  let is := decodedInputs n v es
  let u := run w d
  let old := is.map (readWire u)
  let f := wireMap is.length (n+d.length) is
  let core := guardedCore n v es gs
  have hu : u.length=n+d.length := run_length w d
  have hl : is.length=es.length := outputWires_length _ _
  have hoL : old.length=is.length := by simp [old]
  have hv := decoder_values w v es h
  change readWire u (validWire n v)=eval (readWire w) v ∧ old=es.map (eval (readWire w)) at hv
  have hws := decoder_wires n v es
  have hr : Related f old u := by
    have hh : ∀ i ∈ is, i<u.length := by
      intro i hi; rw [hu]; exact hws.2 i hi
    simpa only [f, ← hu] using mapped_inputs_related u is hh
  have hrel : Related f (run old gs) (run w core) := by
    have hh : wellFormed old.length gs := by simpa [hoL, hl] using hw
    have hu' : (run w d).length = n+d.length := hu
    have hr' : Related (wireMap old.length (run w d).length is) old (run w d) := by
      rw [hoL, hu']
      exact hr
    have ht := compose_remapped old w d gs is hh hr'
    dsimp only at ht
    rw [hoL, hu'] at ht
    exact ht
  have hout : o<(run old gs).length := by rw [run_length, hoL, hl]; exact ho
  have hvcore : readWire (run w core) (validWire n v)=eval (readWire w) v := by
    have hb : validWire n v<u.length := by rw [hu]; exact hws.1
    change readWire (run w (d++gs.map (fun g => g.rename f))) (validWire n v)=_
    rw [run_append, run_preserves u _ _ hb, hv.1]
  have houtput := (hrel o hout).2
  have hc : guardedGates n v es gs o = core++[.binary (validWire n v) (f o) false false false true] := rfl
  change readWire (run w (guardedGates n v es gs o)) (n+(guardedGates n v es gs o).length-1)=_
  rw [hc, run_append]
  have hi : n+(core++[Gate.binary (validWire n v) (f o) false false false true]).length-1=(run w core).length := by
    rw [run_length]; simp only [List.length_append, List.length_singleton]; omega
  rw [hi]
  change readWire ((run w core)++[(Gate.binary (validWire n v) (f o) false false false true).eval (readWire (run w core))]) (run w core).length=_
  rw [readWire_append_last]
  rw [hv.2] at houtput
  simp only [Gate.eval, hvcore, houtput]
  cases eval (readWire w) v <;> cases readWire (run (es.map (eval (readWire w))) gs) o <;> rfl

-- Tseitin clauses, one variable per wire, including shared/repeated input wires.
abbrev Lit := Nat × Bool
abbrev Clause := List Lit
abbrev CNF := List Clause

def clauseSat (r : Nat → Bool) (c : Clause) : Prop := ∃ l ∈ c, r l.1=l.2

def cnfSat (r : Nat → Bool) : CNF → Prop
  | [] => True
  | c::cs => clauseSat r c ∧ cnfSat r cs

def gateCNF (o : Nat) : Gate → CNF
  | .constant b => [[(o,b)]]
  | .binary i j a b c d =>
    [[(i,true),(j,true),(o,a)], [(i,true),(j,false),(o,b)],
     [(i,false),(j,true),(o,c)], [(i,false),(j,false),(o,d)]]

theorem cnf_append (r : Nat → Bool) (a b : CNF) : cnfSat r (a++b) ↔ cnfSat r a ∧ cnfSat r b := by
  induction a with
  | nil => simp [cnfSat]
  | cons c cs ih => simp [cnfSat, ih, and_assoc]

theorem gate_cnf_correct (r : Nat → Bool) (o : Nat) (g : Gate) :
    cnfSat r (gateCNF o g) ↔ r o=g.eval r := by
  cases g with
  | constant b => simp [gateCNF, cnfSat, clauseSat, Gate.eval]
  | binary i j a b c d =>
    cases hi : r i <;> cases hj : r j <;>
      simp [gateCNF, cnfSat, clauseSat, Gate.eval, hi, hj]

def gatesCNF (n : Nat) : List Gate → CNF
  | [] => []
  | g::gs => gateCNF n g ++ gatesCNF (n+1) gs

def agrees (r : Nat → Bool) (w : List Bool) : Prop := ∀ i<w.length, r i=readWire w i

theorem gate_agrees (r : Nat → Bool) (w : List Bool) (g : Gate)
    (ha : agrees r w) (hg : g.valid w.length) : g.eval r=g.eval (readWire w) := by
  cases g with
  | constant b => rfl
  | binary i j a b c d => simp [Gate.eval, ha i hg.1, ha j hg.2]

theorem agrees_extend (r : Nat → Bool) (w : List Bool) (b : Bool) :
    agrees r (w++[b]) ↔ agrees r w ∧ r w.length=b := by
  constructor
  · intro h
    constructor
    · intro i hi
      have hb : i<(w++[b]).length := by simp <;> omega
      rw [h i hb, readWire_append_left _ _ _ hi]
    · have hb : w.length<(w++[b]).length := by simp
      rw [h _ hb, readWire_append_last]
  · rintro ⟨ha,hb⟩ i hi
    by_cases h : i<w.length
    · rw [readWire_append_left _ _ _ h]; exact ha i h
    · have he : i=w.length := by simp only [List.length_append,List.length_singleton] at hi; omega
      rw [he,readWire_append_last]; exact hb

theorem agrees_prefix (r : Nat → Bool) (w : List Bool) (gs : List Gate)
    (h : agrees r (run w gs)) : agrees r w := by
  intro i hi
  have hb : i<(run w gs).length := by rw [run_length]; omega
  rw [h i hb, run_preserves w gs i hi]

theorem gates_cnf_correct (r : Nat → Bool) (w : List Bool) (gs : List Gate)
    (hw : wellFormed w.length gs) (ha : agrees r w) :
    cnfSat r (gatesCNF w.length gs) ↔ agrees r (run w gs) := by
  induction gs generalizing w with
  | nil => exact ⟨fun _ => ha, fun _ => trivial⟩
  | cons g gs ih =>
    obtain ⟨hg,ht⟩ := hw
    let b := g.eval (readWire w)
    let u := w++[b]
    have hu : u.length=w.length+1 := by simp [u]
    have hh : wellFormed u.length gs := by rw [hu]; exact ht
    have he : g.eval r=b := gate_agrees r w g ha hg
    change cnfSat r (gateCNF w.length g ++ gatesCNF (w.length+1) gs) ↔ agrees r (run u gs)
    rw [cnf_append, gate_cnf_correct, he, ← hu]
    constructor
    · rintro ⟨hb,hc⟩
      have hU : agrees r u := (agrees_extend r w b).mpr ⟨ha,hb⟩
      exact (ih u hh hU).mp hc
    · intro h
      have hU := agrees_prefix r u gs h
      exact ⟨((agrees_extend r w b).mp hU).2,(ih u hh hU).mpr h⟩

def circuitCNF (n o : Nat) (gs : List Gate) : CNF := gatesCNF n gs ++ [[(o,true)]]

theorem circuit_cnf_projected (w : List Bool) (gs : List Gate) (o : Nat)
    (hw : wellFormed w.length gs) (ho : o<w.length+gs.length) :
    (∃ r : Nat → Bool, agrees r w ∧ cnfSat r (circuitCNF w.length o gs)) ↔
      readWire (run w gs) o=true := by
  have hob : o<(run w gs).length := by rw [run_length]; exact ho
  constructor
  · rintro ⟨r,ha,hc⟩
    have h := (cnf_append r _ _).mp hc
    have hr := (gates_cnf_correct r w gs hw ha).mp h.1
    have hout : r o=true := by simpa [cnfSat, clauseSat] using h.2
    rw [← hr o hob]; exact hout
  · intro h
    let r := readWire (run w gs)
    have hr : agrees r (run w gs) := fun _ _ => rfl
    have ha := agrees_prefix r w gs hr
    refine ⟨r,ha,(cnf_append r _ _).mpr ⟨(gates_cnf_correct r w gs hw ha).mpr hr,?_⟩⟩
    simpa [cnfSat, clauseSat, r] using h

theorem gate_clause_bound (n : Nat) (g : Gate) : (gateCNF n g).length≤4 := by
  cases g <;> simp [gateCNF]

theorem gates_clause_bound (n : Nat) (gs : List Gate) : (gatesCNF n gs).length≤4*gs.length := by
  induction gs generalizing n with
  | nil => simp [gatesCNF]
  | cons g gs ih =>
    have hg := gate_clause_bound n g
    have ht := ih (n+1)
    simp only [gatesCNF, List.length_append,List.length_cons]; omega

theorem circuit_clause_bound (n o : Nat) (gs : List Gate) : (circuitCNF n o gs).length≤4*gs.length+1 := by
  have h := gates_clause_bound n gs
  simp only [circuitCNF,List.length_append,List.length_singleton]; omega

theorem guarded_cnf_projected (w : List Bool) (v : Expr) (es : List Expr) (gs : List Gate) (o : Nat)
    (h : ∀ e ∈ v::es, bounded w.length e) (hw : wellFormed es.length gs) (ho : o<es.length+gs.length) :
    let G := guardedGates w.length v es gs o
    (∃ r : Nat → Bool, agrees r w ∧ cnfSat r (circuitCNF w.length (w.length+G.length-1) G)) ↔
    (eval (readWire w) v && readWire (run (es.map (eval (readWire w))) gs) o)=true := by
  dsimp only
  have hb : w.length+(guardedGates w.length v es gs o).length-1 < w.length+(guardedGates w.length v es gs o).length := by
    rw [guarded_length]; omega
  rw [circuit_cnf_projected _ _ _ (guarded_valid _ _ _ _ _ h hw ho) hb, guarded_eval w v es gs o h hw ho]

-- Explicit CNF serialization (unary variable and length fields).
def boundedCNF (N : Nat) (F : CNF) : Prop :=
  ∀ c ∈ F, c.length ≤ 3 ∧ ∀ l ∈ c, l.1 < N

theorem gate_cnf_bounded (n : Nat) (g : Gate) (h : g.valid n) :
    boundedCNF (n+1) (gateCNF n g) := by
  cases g with
  | constant b =>
    intro c hc
    simp [gateCNF] at hc
    subst c
    simp
  | binary i j a b c d =>
    change i<n ∧ j<n at h
    intro cl hc
    simp only [gateCNF, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with he | he | he | he <;> subst cl <;> constructor
    all_goals try (simp only [List.length_cons, List.length_nil] <;> omega)
    all_goals
      intro l hl
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
      rcases hl with he | he | he <;> subst l <;> simp <;> omega

theorem gates_cnf_bounded (n : Nat) (gs : List Gate) (h : wellFormed n gs) :
    boundedCNF (n+gs.length) (gatesCNF n gs) := by
  induction gs generalizing n with
  | nil => simp [boundedCNF, gatesCNF]
  | cons g gs ih =>
    obtain ⟨hg,ht⟩ := h
    intro c hc
    simp only [gatesCNF,List.mem_append] at hc
    rcases hc with hc | hc
    · obtain ⟨hl,hr⟩ := gate_cnf_bounded n g hg c hc
      refine ⟨hl,fun l hm => ?_⟩
      have hb := hr l hm
      simp only [List.length_cons]; omega
    · obtain ⟨hl,hr⟩ := ih (n+1) ht c hc
      refine ⟨hl,fun l hm => ?_⟩
      have hb := hr l hm
      simp only [List.length_cons]; omega

theorem circuit_cnf_bounded (n o : Nat) (gs : List Gate)
    (hw : wellFormed n gs) (ho : o<n+gs.length) :
    boundedCNF (n+gs.length) (circuitCNF n o gs) := by
  intro c hc
  simp only [circuitCNF,List.mem_append] at hc
  rcases hc with hc | hc
  · exact gates_cnf_bounded n gs hw c hc
  · simp at hc
    subst c
    simp [ho]

def encodeLits : Clause → List Bool
  | [] => []
  | l::ls => encodeNat l.1 ++ [l.2] ++ encodeLits ls

def encodeClauses : CNF → List Bool
  | [] => []
  | c::cs => encodeNat c.length ++ encodeLits c ++ encodeClauses cs

def encodeCNF (N : Nat) (F : CNF) : List Bool :=
  encodeNat N ++ encodeNat F.length ++ encodeClauses F

theorem encode_lits_bound (N : Nat) (c : Clause) (h : ∀ l ∈ c, l.1<N) :
    (encodeLits c).length ≤ c.length*(N+2) := by
  induction c with
  | nil => simp [encodeLits]
  | cons l ls ih =>
    have hl := h l (by simp)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [encodeLits,encodeNat,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
    rw [Nat.succ_mul]; omega

theorem encode_clauses_bound (N : Nat) (F : CNF) (h : boundedCNF N F) :
    (encodeClauses F).length ≤ F.length*(4+3*(N+2)) := by
  induction F with
  | nil => simp [encodeClauses]
  | cons c cs ih =>
    obtain ⟨hl,hr⟩ := h c (by simp)
    have hc := encode_lits_bound N c hr
    have hb := Nat.mul_le_mul_right (N+2) hl
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [encodeClauses,encodeNat,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
    rw [Nat.succ_mul]; omega

theorem cnf_encoding_bound (N : Nat) (F : CNF) (h : boundedCNF N F) :
    (encodeCNF N F).length ≤ N+2+F.length*(5+3*(N+2)) := by
  have hb := encode_clauses_bound N F h
  have he : F.length*(5+3*(N+2))=F.length+F.length*(4+3*(N+2)) := by ring
  rw [he]
  simp [encodeCNF,encodeNat]; omega

theorem circuit_cnf_encoding_bound (n o : Nat) (gs : List Gate)
    (hw : wellFormed n gs) (ho : o<n+gs.length) :
    (encodeCNF (n+gs.length) (circuitCNF n o gs)).length ≤
      n+gs.length+2+(4*gs.length+1)*(5+3*(n+gs.length+2)) := by
  have h := cnf_encoding_bound _ _ (circuit_cnf_bounded n o gs hw ho)
  have hb := Nat.mul_le_mul_right (5+3*(n+gs.length+2)) (circuit_clause_bound n o gs)
  omega

-- Connect the actual selected-fiber table with the composed CNF, for any
-- input whose code matches exactly one entry. Row synthesis is from FV8-C.
def tableExprs (k : Nat) (xs : List Entry) : List Expr :=
  (List.range k).map (fun j => outputExpr j xs)

theorem table_exprs_bounded (n k : Nat) (xs : List Entry)
    (h : ∀ a ∈ xs, a.code.length ≤ n)
    (hr : ∀ j<k, ∀ a ∈ xs, ∀ i ∈ (getRow a j).wires, i<n) :
    ∀ e ∈ validExpr xs :: tableExprs k xs, bounded n e := by
  intro e he
  rcases List.mem_cons.mp he with he | he
  · subst e; exact valid_bounded n xs h
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
    exact output_bounded n j xs (fun a ha => ⟨h a ha,hr j (List.mem_range.mp hj) a ha⟩)

theorem table_cnf_selected (w : List Bool) (k : Nat) (xs : List Entry) (gs : List Gate) (o : Nat)
    (a : Entry) (ha : a ∈ xs) (hm : codeMatches (readWire w) 0 a.code=true)
    (hu : ∀ b ∈ xs, codeMatches (readWire w) 0 b.code=true → b=a)
    (h : ∀ e ∈ validExpr xs :: tableExprs k xs, bounded w.length e)
    (hw : wellFormed k gs) (ho : o<k+gs.length) :
    let G := guardedGates w.length (validExpr xs) (tableExprs k xs) gs o
    (∃ r : Nat → Bool, agrees r w ∧ cnfSat r (circuitCNF w.length (w.length+G.length-1) G)) ↔
      readWire (run ((List.range k).map (fun j => rowValue (readWire w) (getRow a j))) gs) o=true := by
  have hl : (tableExprs k xs).length=k := by simp [tableExprs]
  have hw' : wellFormed (tableExprs k xs).length gs := by rw [hl]; exact hw
  have ho' : o<(tableExprs k xs).length+gs.length := by rw [hl]; exact ho
  have hv : eval (readWire w) (validExpr xs)=true := (valid_eval _ _).mpr ⟨a,ha,hm⟩
  have he : (tableExprs k xs).map (eval (readWire w)) =
      (List.range k).map (fun j => rowValue (readWire w) (getRow a j)) := by
    simp only [tableExprs,List.map_map,Function.comp_apply]
    apply List.map_congr_left
    intro j hj
    exact output_unique _ j xs a ha hm hu
  dsimp only
  have hp := guarded_cnf_projected w (validExpr xs) (tableExprs k xs) gs o h hw' ho'
  dsimp only at hp
  rw [hp, hv, he] <;> simp

theorem table_cnf_invalid (w : List Bool) (k : Nat) (xs : List Entry) (gs : List Gate) (o : Nat)
    (hn : ∀ a ∈ xs, codeMatches (readWire w) 0 a.code≠true)
    (h : ∀ e ∈ validExpr xs :: tableExprs k xs, bounded w.length e)
    (hw : wellFormed k gs) (ho : o<k+gs.length) :
    let G := guardedGates w.length (validExpr xs) (tableExprs k xs) gs o
    ¬ ∃ r : Nat → Bool, agrees r w ∧ cnfSat r (circuitCNF w.length (w.length+G.length-1) G) := by
  have hl : (tableExprs k xs).length=k := by simp [tableExprs]
  have hw' : wellFormed (tableExprs k xs).length gs := by rw [hl]; exact hw
  have ho' : o<(tableExprs k xs).length+gs.length := by rw [hl]; exact ho
  dsimp only
  have hp := guarded_cnf_projected w (validExpr xs) (tableExprs k xs) gs o h hw' ho'
  dsimp only at hp
  rw [hp, invalid_rejected _ _ _ hn] <;> simp

end ProjectedCensusFV8D

#print axioms ProjectedCensusFV8D.index_width
#print axioms ProjectedCensusFV8D.index_roundtrip
#print axioms ProjectedCensusFV8D.index_injective
#print axioms ProjectedCensusFV8D.matches_unique
#print axioms ProjectedCensusFV8D.matching_indices_unique
#print axioms ProjectedCensusFV8D.valid_bounded
#print axioms ProjectedCensusFV8D.outputWires_length
#print axioms ProjectedCensusFV8D.decoder_values
#print axioms ProjectedCensusFV8D.decoder_wires
#print axioms ProjectedCensusFV8D.mapped_inputs_related
#print axioms ProjectedCensusFV8D.guarded_length
#print axioms ProjectedCensusFV8D.guarded_valid
#print axioms ProjectedCensusFV8D.guarded_eval
#print axioms ProjectedCensusFV8D.cnf_append
#print axioms ProjectedCensusFV8D.gate_cnf_correct
#print axioms ProjectedCensusFV8D.gate_agrees
#print axioms ProjectedCensusFV8D.agrees_extend
#print axioms ProjectedCensusFV8D.agrees_prefix
#print axioms ProjectedCensusFV8D.gates_cnf_correct
#print axioms ProjectedCensusFV8D.circuit_cnf_projected
#print axioms ProjectedCensusFV8D.gate_clause_bound
#print axioms ProjectedCensusFV8D.gates_clause_bound
#print axioms ProjectedCensusFV8D.circuit_clause_bound
#print axioms ProjectedCensusFV8D.guarded_cnf_projected
#print axioms ProjectedCensusFV8D.gate_cnf_bounded
#print axioms ProjectedCensusFV8D.gates_cnf_bounded
#print axioms ProjectedCensusFV8D.circuit_cnf_bounded
#print axioms ProjectedCensusFV8D.encode_lits_bound
#print axioms ProjectedCensusFV8D.encode_clauses_bound
#print axioms ProjectedCensusFV8D.cnf_encoding_bound
#print axioms ProjectedCensusFV8D.circuit_cnf_encoding_bound
#print axioms ProjectedCensusFV8D.table_exprs_bounded
#print axioms ProjectedCensusFV8D.table_cnf_selected
#print axioms ProjectedCensusFV8D.table_cnf_invalid
