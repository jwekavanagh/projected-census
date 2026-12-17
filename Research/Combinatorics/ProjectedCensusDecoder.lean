import Research.Combinatorics.ProjectedCensusDAG

namespace Research.ProjectedCensus.Decoder

open Research.ProjectedCensus.DAG

/-- A Boolean expression with explicit input positions. The flag on a binary
node selects XOR (true) or AND (false). No oracle calls occur in the decoder. -/
inductive Expr where
  | lit : Bool → Expr
  | input : Nat → Expr
  | bin : Bool → Expr → Expr → Expr
  deriving Repr, DecidableEq

def value (xs : List Bool) : Expr → Bool
  | .lit b => b
  | .input i => read xs i
  | .bin p a b => if p then value xs a != value xs b else value xs a && value xs b

def size : Expr → Nat
  | .lit _ | .input _ => 1
  | .bin _ a b => size a + size b + 1

def Fits (n : Nat) : Expr → Prop
  | .lit _ => True
  | .input i => i < n
  | .bin _ a b => Fits n a ∧ Fits n b

def trace (xs : List Bool) : Expr → List Bool
  | .lit b => [b]
  | .input i => [read xs i]
  | .bin p a b => value xs (.bin p a b) :: (trace xs b ++ trace xs a)

def binaryGate (p : Bool) (r : Nat) : Gate :=
  ⟨if p then .parity else .conj, [r, 0]⟩

def compile : Expr → Nat → List Gate
  | .lit b, _ => [⟨if b then .one else .zero, []⟩]
  | .input i, k => [⟨.copy, [k+i]⟩]
  | .bin p a b, k =>
      (compile a k ++ compile b (k+size a)) ++ [binaryGate p (size b)]

theorem read_shift (pre xs : List Bool) (i : Nat) :
    read (pre ++ xs) (pre.length + i) = read xs i := by
  induction pre with
  | nil => simp
  | cons b pre ih =>
    change read (b :: (pre ++ xs)) (pre.length + 1 + i) = read xs i
    have he : pre.length + 1 + i = (pre.length + i) + 1 := by omega
    rw [he]
    exact ih

theorem size_pos (e : Expr) : 0 < size e := by
  cases e <;> simp [size] <;> omega

theorem trace_length (xs : List Bool) (e : Expr) :
    (trace xs e).length = size e := by
  induction e with
  | lit b => rfl
  | input i => rfl
  | bin p a b ha hb => simp only [trace, size, List.length_cons, List.length_append, ha, hb]; omega

theorem trace_head (xs : List Bool) (e : Expr) (tail : List Bool) :
    read (trace xs e ++ tail) 0 = value xs e := by
  cases e <;> rfl

theorem compile_length (e : Expr) (k : Nat) :
    (compile e k).length = size e := by
  induction e generalizing k with
  | lit b => rfl
  | input i => rfl
  | bin p a b ha hb => simp [compile, size, ha, hb, Nat.add_assoc]

theorem eval_binary (O : List Bool → Bool) (p : Bool) (r : Nat) (xs : List Bool) :
    evalGate O (binaryGate p r) xs =
      (if p then read xs r != read xs 0 else read xs r && read xs 0) := by
  cases p <;> rfl

/-- Exact emitted register trace, not merely correctness of an abstract evaluator. -/
theorem compile_semantics (O : List Bool → Bool) (e : Expr) (pre xs : List Bool) :
    run O (compile e pre.length) (pre ++ xs) = trace xs e ++ (pre ++ xs) := by
  induction e generalizing pre with
  | lit b => cases b <;> rfl
  | input i =>
    change evalGate O ⟨.copy, [pre.length+i]⟩ (pre ++ xs) :: (pre ++ xs) =
      read xs i :: (pre ++ xs)
    simp only [evalGate, readList, applyOp, read_shift]
  | bin p a b ha hb =>
    have hlen : (trace xs a ++ pre).length = pre.length + size a := by
      simp only [List.length_append, trace_length]; omega
    have hright := hb (trace xs a ++ pre)
    rw [hlen] at hright
    simp only [List.append_assoc] at hright
    simp only [compile, run_append]
    rw [ha pre, hright]
    have hleft : read (trace xs b ++ (trace xs a ++ (pre ++ xs))) (size b) = value xs a := by
      have h := read_shift (trace xs b) (trace xs a ++ (pre ++ xs)) 0
      rw [trace_length, Nat.add_zero] at h
      rw [h, trace_head]
    have hr : read (trace xs b ++ (trace xs a ++ (pre ++ xs))) 0 = value xs b := trace_head xs b _
    change evalGate O (binaryGate p (size b)) _ :: _ = _
    rw [eval_binary, hleft, hr]
    simp only [trace, value, List.cons_append, List.append_assoc]

theorem compile_wf (e : Expr) (n k : Nat) (h : Fits n e) :
    WellFormed (k+n) (compile e k) := by
  induction e generalizing k with
  | lit b => cases b <;> simp [compile, WellFormed, arityOK]
  | input i =>
    change i < n at h
    simp [compile, WellFormed, arityOK] <;> omega
  | bin p a b ha hb =>
    rcases h with ⟨hA,hB⟩
    have h1 := ha k hA
    have h2 := hb (k+size a) hB
    have he : k+n+(compile a k).length = k+size a+n := by rw [compile_length]; omega
    have h2' : WellFormed (k+n+(compile a k).length) (compile b (k+size a)) := by rw [he]; exact h2
    have hab := wf_append _ _ _ h1 h2'
    have hlast : WellFormed (k+n+(compile a k ++ compile b (k+size a)).length) [binaryGate p (size b)] := by
      have hpa := size_pos a
      have hpb := size_pos b
      cases p <;> simp [binaryGate, WellFormed, arityOK, compile_length] <;> omega
    exact wf_append _ _ _ hab hlast

theorem compile_occurrences (e : Expr) (k : Nat) :
    occurrences (compile e k) ≤ 3 * size e := by
  induction e generalizing k with
  | lit b => cases b <;> change (1 : Nat) ≤ 3 <;> decide
  | input i => change (2 : Nat) ≤ 3; decide
  | bin p a b ha hb =>
    have h1 := ha k
    have h2 := hb (k+size a)
    simp only [compile, occurrences_append, occurrences, binaryGate, List.length_cons, List.length_nil, size]
    omega

def totalSize : List Expr → Nat
  | [] => 0
  | e :: es => size e + totalSize es

def compileAll : List Expr → Nat → List Gate
  | [], _ => []
  | e :: es, k => compileAll es k ++ compile e (k+totalSize es)

def traceAll (xs : List Bool) : List Expr → List Bool
  | [] => []
  | e :: es => trace xs e ++ traceAll xs es

def positions : List Expr → List Nat
  | [] => []
  | e :: es => 0 :: (positions es).map (fun i => size e+i)

theorem traceAll_length (xs : List Bool) (es : List Expr) :
    (traceAll xs es).length = totalSize es := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [traceAll, totalSize, trace_length, ih]

theorem compileAll_length (es : List Expr) (k : Nat) :
    (compileAll es k).length = totalSize es := by
  induction es generalizing k with
  | nil => rfl
  | cons e es ih => simp [compileAll, totalSize, compile_length, ih, Nat.add_comm]

theorem compileAll_semantics (O : List Bool → Bool) (es : List Expr) (pre xs : List Bool) :
    run O (compileAll es pre.length) (pre ++ xs) = traceAll xs es ++ (pre ++ xs) := by
  induction es generalizing pre with
  | nil => rfl
  | cons e es ih =>
    have hlen : (traceAll xs es ++ pre).length = pre.length + totalSize es := by
      simp only [List.length_append, traceAll_length]; omega
    have h := compile_semantics O e (traceAll xs es ++ pre) xs
    rw [hlen] at h
    simp only [List.append_assoc] at h
    simp only [compileAll, run_append, ih, traceAll, List.append_assoc]
    exact h

theorem compileAll_wf (es : List Expr) (n k : Nat) (h : ∀ e ∈ es, Fits n e) :
    WellFormed (k+n) (compileAll es k) := by
  induction es generalizing k with
  | nil => trivial
  | cons e es ih =>
    have he := h e (by simp)
    have ht : ∀ a ∈ es, Fits n a := by intro a ha; exact h a (by simp [ha])
    have h1 := ih k ht
    have h2 := compile_wf e n (k+totalSize es) he
    have heq : k+n+(compileAll es k).length = k+totalSize es+n := by rw [compileAll_length]; omega
    have h2' : WellFormed (k+n+(compileAll es k).length) (compile e (k+totalSize es)) := by
      rw [heq]
      exact h2
    exact wf_append _ _ _ h1 h2'

theorem compileAll_occurrences (es : List Expr) (k : Nat) :
    occurrences (compileAll es k) ≤ 3 * totalSize es := by
  induction es generalizing k with
  | nil => change (0 : Nat) ≤ 0; decide
  | cons e es ih =>
    have h1 := ih k
    have h2 := compile_occurrences e (k+totalSize es)
    simp only [compileAll, occurrences_append, totalSize]
    omega

theorem positions_length (es : List Expr) : (positions es).length = es.length := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [positions, ih]

theorem positions_bound (es : List Expr) : ∀ i ∈ positions es, i < totalSize es := by
  induction es with
  | nil => simp [positions]
  | cons e es ih =>
    intro i hi
    simp only [positions, List.mem_cons, List.mem_map] at hi
    rcases hi with rfl | ⟨j,hj,rfl⟩
    · have hp := size_pos e
      simp only [totalSize]; omega
    · have hp := ih j hj
      simp only [totalSize]; omega

theorem readList_shift (pre xs : List Bool) (rs : List Nat) :
    readList (pre ++ xs) (rs.map (fun i => pre.length+i)) = readList xs rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [List.map_cons, readList, read_shift, ih]

theorem positions_semantics (xs tail : List Bool) (es : List Expr) :
    readList (traceAll xs es ++ tail) (positions es) = es.map (value xs) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have h := readList_shift (trace xs e) (traceAll xs es ++ tail) (positions es)
    rw [trace_length] at h
    simp only [positions, traceAll, List.append_assoc, readList, List.map_cons]
    rw [trace_head, h, ih]

/-- Copy outputs in reverse order so the final prefix is in the requested order. -/
def gather : List Nat → List Gate
  | [] => []
  | r :: rs => gather rs ++ [⟨.copy, [rs.length+r]⟩]

theorem gather_length (rs : List Nat) : (gather rs).length = rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [gather, ih]

theorem gather_semantics (O : List Bool → Bool) (rs : List Nat) (xs : List Bool) :
    run O (gather rs) xs = readList xs rs ++ xs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [gather, run_append, ih]
    have h := read_shift (readList xs rs) xs r
    rw [readList_length] at h
    change read (readList xs rs ++ xs) (rs.length+r) :: (readList xs rs ++ xs) = _
    rw [h] <;> rfl

theorem gather_wf (rs : List Nat) (n : Nat) (h : ∀ i ∈ rs, i < n) :
    WellFormed n (gather rs) := by
  induction rs with
  | nil => trivial
  | cons r rs ih =>
    have hr := h r (by simp)
    have ht : ∀ i ∈ rs, i < n := by intro i hi; exact h i (by simp [hi])
    apply wf_append _ _ _ (ih ht)
    simp [WellFormed, arityOK, gather_length] <;> omega

theorem gather_occurrences (rs : List Nat) : occurrences (gather rs) = 2 * rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [gather, occurrences_append, occurrences, List.length_cons, List.length_nil, ih]; omega

def decoder (es : List Expr) : List Gate := compileAll es 0 ++ gather (positions es)

theorem decoder_semantics (O : List Bool → Bool) (es : List Expr) (xs : List Bool) :
    run O (decoder es) xs = es.map (value xs) ++ (traceAll xs es ++ xs) := by
  have h := compileAll_semantics O es [] xs
  simp only [List.length_nil, List.nil_append] at h
  rw [decoder, run_append, h, gather_semantics, positions_semantics]

theorem decoder_wf (es : List Expr) (n : Nat) (h : ∀ e ∈ es, Fits n e) :
    WellFormed n (decoder es) := by
  have h1 := compileAll_wf es n 0 h
  simp only [Nat.zero_add] at h1
  apply wf_append _ _ _ h1
  apply gather_wf
  intro i hi
  have hp := positions_bound es i hi
  rw [compileAll_length]
  omega

theorem decoder_occurrences (es : List Expr) :
    occurrences (decoder es) ≤ 3*totalSize es + 2*es.length := by
  have h := compileAll_occurrences es 0
  simp only [decoder, occurrences_append, gather_occurrences, positions_length]
  omega

/-- Actual oracle-verifier semantics after the generated decoder, using the
prefix invariant from PC-FV1 A/B. -/
theorem decoder_compose (O : List Bool → Bool) (es : List Expr) (V : List Gate)
    (xs : List Bool) (hv : WellFormed es.length V) :
    run O (decoder es ++ V) xs =
      run O V (es.map (value xs)) ++ (traceAll xs es ++ xs) := by
  rw [run_append, decoder_semantics]
  apply run_prefix
  simpa using hv

/-- Affine rows are explicit XOR expressions. Input positions are supplied by
an affine-coordinate certificate; constructing that certificate is separate. -/
def affine (bias : Bool) : List Nat → Expr
  | [] => .lit bias
  | r :: rs => .bin true (.input r) (affine bias rs)

def affineValue (xs : List Bool) (bias : Bool) : List Nat → Bool
  | [] => bias
  | r :: rs => read xs r != affineValue xs bias rs

theorem affine_semantics (xs : List Bool) (bias : Bool) (rs : List Nat) :
    value xs (affine bias rs) = affineValue xs bias rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [affine, value, affineValue, ih]

theorem affine_size (bias : Bool) (rs : List Nat) :
    size (affine bias rs) = 2*rs.length+1 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [affine, size, ih, List.length_cons]; omega

def chooseExpr (c a b : Expr) : Expr :=
  .bin true (.bin false c a) (.bin false (.bin true c (.lit true)) b)

theorem choose_semantics (xs : List Bool) (c a b : Expr) :
    value xs (chooseExpr c a b) = if value xs c then value xs a else value xs b := by
  simp only [chooseExpr, value]
  cases value xs c <;> cases value xs a <;> cases value xs b <;> decide

/-- Compare a fixed tag against explicitly named input positions. -/
def tagTest : List (Nat × Bool) → Expr
  | [] => .lit true
  | (i,b) :: ts => .bin false (.bin true (.input i) (.lit (!b))) (tagTest ts)

def tagMatches (xs : List Bool) : List (Nat × Bool) → Bool
  | [] => true
  | (i,b) :: ts => (read xs i == b) && tagMatches xs ts

theorem tag_semantics (xs : List Bool) (ts : List (Nat × Bool)) :
    value xs (tagTest ts) = tagMatches xs ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rcases t with ⟨i,b⟩
    simp only [tagTest, tagMatches, value, ih, if_true, if_false]
    cases b <;> cases read xs i <;> rfl

def mux (default : Expr) : List (List (Nat × Bool) × Expr) → Expr
  | [] => default
  | (ts,e) :: rows => chooseExpr (tagTest ts) e (mux default rows)

def lookup (xs : List Bool) (default : Expr) : List (List (Nat × Bool) × Expr) → Bool
  | [] => value xs default
  | (ts,e) :: rows => if tagMatches xs ts then value xs e else lookup xs default rows

theorem mux_semantics (xs : List Bool) (default : Expr)
    (rows : List (List (Nat × Bool) × Expr)) :
    value xs (mux default rows) = lookup xs default rows := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    rcases row with ⟨ts,e⟩
    simp only [mux, lookup, choose_semantics, tag_semantics, ih]

theorem tag_size (ts : List (Nat × Bool)) : size (tagTest ts) = 4*ts.length+1 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rcases t with ⟨i,b⟩
    simp only [tagTest, size, ih, List.length_cons]
    omega

def rowBudget : List (List (Nat × Bool) × Expr) → Nat
  | [] => 0
  | (ts,e) :: rows => 8*ts.length+size e+7+rowBudget rows

theorem mux_size (default : Expr) (rows : List (List (Nat × Bool) × Expr)) :
    size (mux default rows) = size default + rowBudget rows := by
  induction rows with
  | nil => simp [mux, rowBudget]
  | cons row rows ih =>
    rcases row with ⟨ts,e⟩
    simp only [mux, chooseExpr, size, tag_size, ih, rowBudget]
    omega

def validIndex (tags : List (List (Nat × Bool))) : Expr :=
  mux (.lit false) (tags.map (fun ts => (ts,.lit true)))

theorem validIndex_semantics (xs : List Bool) (tags : List (List (Nat × Bool))) :
    value xs (validIndex tags) = tags.any (tagMatches xs) := by
  induction tags with
  | nil => rfl
  | cons ts tags ih =>
    change value xs (chooseExpr (tagTest ts) (.lit true) (validIndex tags)) = _
    rw [choose_semantics, tag_semantics, ih]
    cases h : tagMatches xs ts <;> simp [List.any_cons, h, value]

end Research.ProjectedCensus.Decoder

#print axioms Research.ProjectedCensus.Decoder.read_shift
#print axioms Research.ProjectedCensus.Decoder.size_pos
#print axioms Research.ProjectedCensus.Decoder.trace_length
#print axioms Research.ProjectedCensus.Decoder.trace_head
#print axioms Research.ProjectedCensus.Decoder.compile_length
#print axioms Research.ProjectedCensus.Decoder.eval_binary
#print axioms Research.ProjectedCensus.Decoder.compile_semantics
#print axioms Research.ProjectedCensus.Decoder.compile_wf
#print axioms Research.ProjectedCensus.Decoder.compile_occurrences
#print axioms Research.ProjectedCensus.Decoder.traceAll_length
#print axioms Research.ProjectedCensus.Decoder.compileAll_length
#print axioms Research.ProjectedCensus.Decoder.compileAll_semantics
#print axioms Research.ProjectedCensus.Decoder.compileAll_wf
#print axioms Research.ProjectedCensus.Decoder.compileAll_occurrences
#print axioms Research.ProjectedCensus.Decoder.positions_length
#print axioms Research.ProjectedCensus.Decoder.positions_bound
#print axioms Research.ProjectedCensus.Decoder.readList_shift
#print axioms Research.ProjectedCensus.Decoder.positions_semantics
#print axioms Research.ProjectedCensus.Decoder.gather_length
#print axioms Research.ProjectedCensus.Decoder.gather_semantics
#print axioms Research.ProjectedCensus.Decoder.gather_wf
#print axioms Research.ProjectedCensus.Decoder.gather_occurrences
#print axioms Research.ProjectedCensus.Decoder.decoder_semantics
#print axioms Research.ProjectedCensus.Decoder.decoder_wf
#print axioms Research.ProjectedCensus.Decoder.decoder_occurrences
#print axioms Research.ProjectedCensus.Decoder.decoder_compose
#print axioms Research.ProjectedCensus.Decoder.affine_semantics
#print axioms Research.ProjectedCensus.Decoder.affine_size
#print axioms Research.ProjectedCensus.Decoder.choose_semantics
#print axioms Research.ProjectedCensus.Decoder.tag_semantics
#print axioms Research.ProjectedCensus.Decoder.mux_semantics
#print axioms Research.ProjectedCensus.Decoder.tag_size
#print axioms Research.ProjectedCensus.Decoder.mux_size
#print axioms Research.ProjectedCensus.Decoder.validIndex_semantics
