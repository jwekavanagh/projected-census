module
public import Research.Combinatorics.ProjectedCensusFV8B

/-! FV8-C candidates: explicit Boolean decoder expressions, a gate compiler,
and a self-delimiting unary circuit encoding. No complexity collapse asserted. -/
@[expose] public section
namespace ProjectedCensusFV8C
open ProjectedCensusFV8 ProjectedCensusFV8B

inductive Expr where
  | const : Bool → Expr
  | input : Nat → Expr
  | bin : Bool → Bool → Bool → Bool → Expr → Expr → Expr

def eval (r : Nat → Bool) : Expr → Bool
  | .const b => b
  | .input i => r i
  | .bin a b c d x y => (Gate.binary 0 1 a b c d).eval
      (fun i => if i = 0 then eval r x else eval r y)

def bounded (n : Nat) : Expr → Prop
  | .const _ => True
  | .input i => i < n
  | .bin _ _ _ _ x y => bounded n x ∧ bounded n y

def size : Expr → Nat
  | .const _ => 1
  | .input _ => 1
  | .bin _ _ _ _ x y => size x + size y + 1

theorem size_pos (e : Expr) : 0 < size e := by
  cases e <;> simp [size]

def compile (n : Nat) : Expr → List Gate
  | .const b => [.constant b]
  | .input i => [.binary i i false false true true]
  | .bin a b c d x y =>
    let gx := compile n x
    let gy := compile (n + gx.length) y
    gx ++ gy ++ [.binary (n+gx.length-1) (n+gx.length+gy.length-1) a b c d]

theorem compile_length (n : Nat) (e : Expr) : (compile n e).length = size e := by
  induction e generalizing n with
  | const b => rfl
  | input i => rfl
  | bin a b c d x y ihx ihy => simp [compile, size, ihx, ihy, Nat.add_assoc]

theorem bounded_mono (e : Expr) {n m : Nat} (h : bounded n e) (hm : n ≤ m) : bounded m e := by
  induction e with
  | const b => trivial
  | input i => exact lt_of_lt_of_le h hm
  | bin a b c d x y ihx ihy => exact ⟨ihx h.1, ihy h.2⟩

theorem compile_valid (n : Nat) (e : Expr) (h : bounded n e) : wellFormed n (compile n e) := by
  induction e generalizing n with
  | const b => simp [compile, wellFormed, Gate.valid]
  | input i => exact ⟨⟨h,h⟩, trivial⟩
  | bin a b c d x y ihx ihy =>
    let gx := compile n x
    let gy := compile (n+gx.length) y
    have hx : wellFormed n gx := ihx n h.1
    have hy : wellFormed (n+gx.length) gy := ihy _ (bounded_mono y h.2 (by omega))
    have px : 0 < gx.length := by dsimp [gx]; rw [compile_length]; exact size_pos x
    have py : 0 < gy.length := by dsimp [gy]; rw [compile_length]; exact size_pos y
    change wellFormed n ((gx++gy)++[.binary (n+gx.length-1) (n+gx.length+gy.length-1) a b c d])
    apply (wellFormed_append n _ _).mpr
    constructor
    · exact (wellFormed_append n gx gy).mpr ⟨hx,hy⟩
    · simp only [List.length_append, wellFormed, Gate.valid]
      exact ⟨⟨by omega, by omega⟩, trivial⟩

theorem run_preserves (w : List Bool) (gs : List Gate) (i : Nat) (hi : i < w.length) :
    readWire (run w gs) i = readWire w i := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change readWire (run (w++[g.eval (readWire w)]) gs) i = readWire w i
    have hb : i < (w++[g.eval (readWire w)]).length := by simp only [List.length_append, List.length_singleton]; omega
    rw [ih _ hb, readWire_append_left _ _ _ hi]

theorem eval_congr (e : Expr) (n : Nat) (r s : Nat → Bool)
    (he : bounded n e) (h : ∀ i<n, r i = s i) : eval r e = eval s e := by
  induction e with
  | const b => rfl
  | input i => exact h i he
  | bin a b c d x y ihx ihy => simp only [eval, ihx he.1, ihy he.2]

-- The last wire of the compiled expression is its value. The proof uses the
-- inherited straight-line semantics, not an abstract circuit existence premise.
theorem compile_eval (w : List Bool) (e : Expr) (h : bounded w.length e) :
    readWire (run w (compile w.length e)) (w.length + (compile w.length e).length - 1) =
      eval (readWire w) e := by
  induction e generalizing w with
  | const b => simp [compile, run, eval, Gate.eval, readWire_append_last]
  | input i =>
    simp [compile, run, eval, Gate.eval, readWire_append_last]
  | bin a b c d x y ihx ihy =>
    let gx := compile w.length x
    let wx := run w gx
    let gy := compile wx.length y
    let wy := run wx gy
    have lx : wx.length = w.length+gx.length := run_length w gx
    have ly : wy.length = wx.length+gy.length := run_length wx gy
    have px : 0 < gx.length := by dsimp [gx]; rw [compile_length]; exact size_pos x
    have py : 0 < gy.length := by dsimp [gy]; rw [compile_length]; exact size_pos y
    have hx : readWire wx (wx.length-1) = eval (readWire w) x := by
      rw [lx]; exact ihx w h.1
    have hy : readWire wy (wy.length-1) = eval (readWire wx) y := by
      rw [ly]; exact ihy wx (bounded_mono y h.2 (by omega))
    have hy' : eval (readWire wx) y = eval (readWire w) y :=
      eval_congr y w.length _ _ h.2 (fun i hi => run_preserves w gx i hi)
    have hx' : readWire wy (wx.length-1) = eval (readWire w) x := by
      rw [run_preserves wx gy _ (by omega), hx]
    have hc : compile w.length (.bin a b c d x y) =
        gx++gy++[.binary (wx.length-1) (wy.length-1) a b c d] := by
      simp only [compile]; rw [← lx]; rw [← ly]
    rw [hc]
    have hout : w.length + (gx++gy++[Gate.binary (wx.length-1) (wy.length-1) a b c d]).length-1 = wy.length := by
      simp only [List.length_append, List.length_singleton]; omega
    rw [hout, run_append, run_append]
    change readWire (wy++[(Gate.binary (wx.length-1) (wy.length-1) a b c d).eval (readWire wy)]) wy.length = _
    rw [readWire_append_last]
    simp [Gate.eval, eval, hx', hy, hy']

-- Explicit decoder logic: equality test on index bits, parity of selected free
-- coordinates plus a constant (one affine matrix row), OR of guarded rows.
def andE (x y : Expr) := Expr.bin false false false true x y
def orE (x y : Expr) := Expr.bin false true true true x y
def xorE (x y : Expr) := Expr.bin false true true false x y

theorem eval_and (r : Nat → Bool) (x y : Expr) : eval r (andE x y) = (eval r x && eval r y) := by
  cases hx : eval r x <;> cases hy : eval r y <;> simp [andE, eval, Gate.eval, hx, hy]

theorem eval_or (r : Nat → Bool) (x y : Expr) : eval r (orE x y) = (eval r x || eval r y) := by
  cases hx : eval r x <;> cases hy : eval r y <;> simp [orE, eval, Gate.eval, hx, hy]

theorem eval_xor (r : Nat → Bool) (x y : Expr) : eval r (xorE x y) = (eval r x != eval r y) := by
  cases hx : eval r x <;> cases hy : eval r y <;> simp [xorE, eval, Gate.eval, hx, hy]

def guard (i : Nat) : List Bool → Expr
  | [] => .const true
  | b::bs => andE (xorE (.input i) (.const (!b))) (guard (i+1) bs)

def codeMatches (r : Nat → Bool) (i : Nat) : List Bool → Bool
  | [] => true
  | b::bs => (r i == b) && codeMatches r (i+1) bs

theorem guard_eval (r : Nat → Bool) (i : Nat) (bs : List Bool) : eval r (guard i bs) = codeMatches r i bs := by
  induction bs generalizing i with
  | nil => rfl
  | cons b bs ih =>
    simp only [guard, codeMatches, eval_and, eval_xor, eval, ih]
    cases r i <;> cases b <;> rfl

theorem guard_size (i : Nat) (bs : List Bool) : size (guard i bs) = 4*bs.length+1 := by
  induction bs generalizing i with
  | nil => rfl
  | cons b bs ih => simp [guard, andE, xorE, size, ih]; omega

structure Row where
  constant : Bool
  wires : List Nat

def parity (r : Nat → Bool) : List Nat → Bool
  | [] => false
  | i::is => r i != parity r is

def parityExpr : List Nat → Expr
  | [] => .const false
  | i::is => xorE (.input i) (parityExpr is)

def rowExpr (row : Row) := xorE (.const row.constant) (parityExpr row.wires)

def rowValue (r : Nat → Bool) (row : Row) := row.constant != parity r row.wires

theorem parity_eval (r : Nat → Bool) (is : List Nat) : eval r (parityExpr is) = parity r is := by
  induction is with
  | nil => rfl
  | cons i is ih => simp [parityExpr, parity, eval_xor, eval, ih]

theorem row_eval (r : Nat → Bool) (row : Row) : eval r (rowExpr row) = rowValue r row := by
  simp [rowExpr, rowValue, eval_xor, eval, parity_eval]

theorem parity_size (is : List Nat) : size (parityExpr is) = 2*is.length+1 := by
  induction is with
  | nil => rfl
  | cons i is ih => simp [parityExpr, xorE, size, ih]; omega

theorem row_size (row : Row) : size (rowExpr row) = 2*row.wires.length+3 := by
  simp [rowExpr, xorE, size, parity_size]; omega

structure Entry where
  code : List Bool
  rows : List Row

def zeroRow : Row := ⟨false, []⟩
def getRow (a : Entry) (j : Nat) : Row := (a.rows[j]?).getD zeroRow

def validExpr : List Entry → Expr
  | [] => .const false
  | a::as => orE (guard 0 a.code) (validExpr as)

def outputExpr (j : Nat) : List Entry → Expr
  | [] => .const false
  | a::as => orE (andE (guard 0 a.code) (rowExpr (getRow a j))) (outputExpr j as)

theorem valid_eval (r : Nat → Bool) (xs : List Entry) :
    eval r (validExpr xs) = true ↔ ∃ a ∈ xs, codeMatches r 0 a.code = true := by
  induction xs with
  | nil => simp [validExpr, eval]
  | cons a as ih =>
    simp only [validExpr, eval_or, guard_eval, Bool.or_eq_true, ih]
    constructor
    · rintro (hm | ⟨b,hb,hm⟩)
      · exact ⟨a,by simp,hm⟩
      · exact ⟨b,List.mem_cons_of_mem _ hb,hm⟩
    · rintro ⟨b,hb,hm⟩
      rcases List.mem_cons.mp hb with he | ht
      · subst b; exact Or.inl hm
      · exact Or.inr ⟨b,ht,hm⟩

theorem output_eval (r : Nat → Bool) (j : Nat) (xs : List Entry) :
    eval r (outputExpr j xs) = true ↔
      ∃ a ∈ xs, codeMatches r 0 a.code = true ∧ rowValue r (getRow a j) = true := by
  induction xs with
  | nil => simp [outputExpr, eval]
  | cons a as ih =>
    simp only [outputExpr, eval_or, eval_and, guard_eval, row_eval, Bool.or_eq_true, Bool.and_eq_true, ih]
    constructor
    · rintro (⟨hm,hv⟩ | ⟨b,hb,hm,hv⟩)
      · exact ⟨a,by simp,hm,hv⟩
      · exact ⟨b,List.mem_cons_of_mem _ hb,hm,hv⟩
    · rintro ⟨b,hb,hm,hv⟩
      rcases List.mem_cons.mp hb with he | ht
      · subst b; exact Or.inl ⟨hm,hv⟩
      · exact Or.inr ⟨b,ht,hm,hv⟩

theorem output_unique (r : Nat → Bool) (j : Nat) (xs : List Entry) (a : Entry)
    (ha : a ∈ xs) (hm : codeMatches r 0 a.code = true)
    (hu : ∀ b ∈ xs, codeMatches r 0 b.code = true → b = a) :
    eval r (outputExpr j xs) = rowValue r (getRow a j) := by
  have h : eval r (outputExpr j xs) = true ↔ rowValue r (getRow a j) = true := by
    rw [output_eval]
    constructor
    · rintro ⟨b,hb,hmb,hv⟩
      simpa [hu b hb hmb] using hv
    · intro hv; exact ⟨a,ha,hm,hv⟩
  cases h₁ : eval r (outputExpr j xs) <;> cases h₂ : rowValue r (getRow a j) <;> simp_all

theorem invalid_rejected (r : Nat → Bool) (xs : List Entry) (accept : Bool)
    (h : ∀ a ∈ xs, codeMatches r 0 a.code ≠ true) :
    (eval r (validExpr xs) && accept) = false := by
  have hv : eval r (validExpr xs) = false := by
    cases he : eval r (validExpr xs) with
    | false => rfl
    | true =>
      obtain ⟨a,ha,hm⟩ := (valid_eval r xs).mp he
      exact (h a ha hm).elim
  simp [hv]

-- Polynomial gate-count bound for individual output expressions, assuming
-- explicit table widths and row lengths. Duplicate rows/wires are allowed.
theorem output_size (j b f : Nat) (xs : List Entry)
    (h : ∀ a ∈ xs, a.code.length ≤ b ∧ (getRow a j).wires.length ≤ f) :
    size (outputExpr j xs) ≤ 1+xs.length*(4*b+2*f+6) := by
  induction xs with
  | nil => simp [outputExpr, size]
  | cons a as ih =>
    obtain ⟨hb,hf⟩ := h a (by simp)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [outputExpr, orE, andE, size, guard_size, row_size, List.length_cons]
    rw [Nat.succ_mul as.length (4*b+2*f+6)]
    omega

-- Compile all decoder outputs into a single topologically ordered gate list.
def batch (n : Nat) : List Expr → List Gate
  | [] => []
  | e::es => compile n e ++ batch (n+(compile n e).length) es

def outputWires (n : Nat) : List Expr → List Nat
  | [] => []
  | e::es => (n+(compile n e).length-1)::outputWires (n+(compile n e).length) es

theorem batch_valid (n : Nat) (es : List Expr) (h : ∀ e ∈ es, bounded n e) : wellFormed n (batch n es) := by
  induction es generalizing n with
  | nil => simp [batch, wellFormed]
  | cons e es ih =>
    change wellFormed n (compile n e ++ batch (n+(compile n e).length) es)
    apply (wellFormed_append n _ _).mpr
    refine ⟨compile_valid n e (h e (by simp)), ih _ ?_⟩
    intro x hx
    exact bounded_mono x (h x (List.mem_cons_of_mem _ hx)) (by omega)

theorem batch_length (n : Nat) (es : List Expr) : (batch n es).length = (es.map size).sum := by
  induction es generalizing n with
  | nil => rfl
  | cons e es ih => simp [batch, ih, compile_length]

theorem batch_wires_valid (n : Nat) (es : List Expr) :
    ∀ j ∈ outputWires n es, j < n+(batch n es).length := by
  induction es generalizing n with
  | nil => simp [outputWires]
  | cons e es ih =>
    intro j hj
    simp only [outputWires, List.mem_cons] at hj
    simp only [batch, List.length_append]
    rcases hj with he | ht
    · subst j
      have hp : 0 < (compile n e).length := by rw [compile_length]; exact size_pos e
      omega
    · have hb := ih (n+(compile n e).length) j ht
      omega

theorem batch_eval (w : List Bool) (es : List Expr) (h : ∀ e ∈ es, bounded w.length e) :
    (outputWires w.length es).map (readWire (run w (batch w.length es))) = es.map (eval (readWire w)) := by
  induction es generalizing w with
  | nil => rfl
  | cons e es ih =>
    let g := compile w.length e
    let u := run w g
    have hu : u.length = w.length+g.length := run_length w g
    have hp : 0 < g.length := by dsimp [g]; rw [compile_length]; exact size_pos e
    have he : readWire u (u.length-1) = eval (readWire w) e := by
      rw [hu]; exact compile_eval w e (h e (by simp))
    have hb : ∀ x ∈ es, bounded u.length x := by
      intro x hx
      exact bounded_mono x (h x (List.mem_cons_of_mem _ hx)) (by omega)
    have hc : es.map (eval (readWire u)) = es.map (eval (readWire w)) := by
      apply List.map_congr_left
      intro x hx
      exact eval_congr x w.length _ _ (h x (List.mem_cons_of_mem _ hx)) (fun i hi => run_preserves w g i hi)
    simp only [batch, outputWires, List.map_cons, run_append]
    change readWire (run u (batch (w.length+g.length) es)) (w.length+g.length-1) ::
      (outputWires (w.length+g.length) es).map (readWire (run u (batch (w.length+g.length) es))) = _
    rw [← hu, run_preserves u _ _ (by omega), he, ih u hb, hc]

theorem guard_bounded (n i : Nat) (bs : List Bool) (h : i+bs.length ≤ n) : bounded n (guard i bs) := by
  induction bs generalizing i with
  | nil => trivial
  | cons b bs ih =>
    change (i<n ∧ True) ∧ bounded n (guard (i+1) bs)
    simp only [List.length_cons] at h
    exact ⟨⟨by omega,trivial⟩,ih _ (by omega)⟩

theorem parity_bounded (n : Nat) (is : List Nat) (h : ∀ i ∈ is, i<n) : bounded n (parityExpr is) := by
  induction is with
  | nil => trivial
  | cons i is ih =>
    exact ⟨h i (by simp), ih (fun j hj => h j (List.mem_cons_of_mem _ hj))⟩

theorem output_bounded (n j : Nat) (xs : List Entry)
    (h : ∀ a ∈ xs, a.code.length ≤ n ∧ ∀ i ∈ (getRow a j).wires, i<n) : bounded n (outputExpr j xs) := by
  induction xs with
  | nil => trivial
  | cons a as ih =>
    have ha := h a (by simp)
    exact ⟨⟨guard_bounded n 0 _ (by simpa using ha.1), ⟨trivial, parity_bounded n _ ha.2⟩⟩,
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))⟩

-- Self-delimiting unary wire indices. This deliberately trades efficiency for
-- a simple polynomial encoding that can be checked without bit-log lemmas.
def encodeNat (n : Nat) : List Bool := List.replicate n true ++ [false]

def parseNat : List Bool → Option (Nat × List Bool)
  | [] => none
  | false::bs => some (0,bs)
  | true::bs => (parseNat bs).map (fun (n,tail) => (n+1,tail))

theorem nat_roundtrip (n : Nat) (tail : List Bool) : parseNat (encodeNat n ++ tail) = some (n,tail) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [encodeNat, List.replicate_succ, List.cons_append] at ih ⊢
    simp [parseNat, ih] <;> simpa [List.append_assoc] using ih

def encodeGate : Gate → List Bool
  | .constant b => [false,b]
  | .binary i j a b c d => [true]++encodeNat i++encodeNat j++[a,b,c,d]

def parseGate : List Bool → Option (Gate × List Bool)
  | false::b::tail => some (.constant b, tail)
  | true::tail => do
    let (i,rest) ← parseNat tail
    let (j,rest) ← parseNat rest
    match rest with
    | a::b::c::d::rest => some (.binary i j a b c d,rest)
    | _ => none
  | _ => none

theorem gate_roundtrip (g : Gate) (tail : List Bool) : parseGate (encodeGate g ++ tail) = some (g,tail) := by
  cases g with
  | constant b => rfl
  | binary i j a b c d => simp [encodeGate, List.append_assoc, parseGate, nat_roundtrip]

def encodeGates : List Gate → List Bool
  | [] => []
  | g::gs => encodeGate g ++ encodeGates gs

def parseGates : Nat → List Bool → Option (List Gate × List Bool)
  | 0, bs => some ([],bs)
  | n+1, bs => do
    let (g,rest) ← parseGate bs
    let (gs,rest) ← parseGates n rest
    pure (g::gs,rest)

theorem gates_roundtrip (gs : List Gate) (tail : List Bool) :
    parseGates gs.length (encodeGates gs ++ tail) = some (gs,tail) := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [encodeGates, List.append_assoc, parseGates, gate_roundtrip, ih]

theorem gate_encoding_bound (g : Gate) (n : Nat) (h : g.valid n) : (encodeGate g).length ≤ 2*n+7 := by
  cases g with
  | constant b => simp [encodeGate] <;> omega
  | binary i j a b c d =>
    change i<n ∧ j<n at h
    simp [encodeGate, encodeNat]; omega

theorem gates_encoding_bound (gs : List Gate) (n : Nat) (h : wellFormed n gs) :
    (encodeGates gs).length ≤ gs.length*(2*(n+gs.length)+7) := by
  induction gs generalizing n with
  | nil => simp [encodeGates]
  | cons g gs ih =>
    obtain ⟨hg,ht⟩ := h
    have h₁ := gate_encoding_bound g n hg
    have h₂ := ih (n+1) ht
    have he : n+1+gs.length = n+(gs.length+1) := by omega
    rw [he] at h₂
    simp only [encodeGates, List.length_append, List.length_cons]
    rw [Nat.succ_mul]
    omega

-- Header: input width, number of gates, and output-wire index.
def encodeCircuit (n o : Nat) (gs : List Gate) : List Bool :=
  encodeNat n ++ encodeNat gs.length ++ encodeNat o ++ encodeGates gs

def parseCircuit (bs : List Bool) : Option (Nat × Nat × List Gate × List Bool) := do
  let (n,bs) ← parseNat bs
  let (g,bs) ← parseNat bs
  let (o,bs) ← parseNat bs
  let (gs,bs) ← parseGates g bs
  pure (n,o,gs,bs)

theorem circuit_roundtrip (n o : Nat) (gs : List Gate) (tail : List Bool) :
    parseCircuit (encodeCircuit n o gs ++ tail) = some (n,o,gs,tail) := by
  simp [encodeCircuit, List.append_assoc, parseCircuit, nat_roundtrip, gates_roundtrip]

theorem circuit_encoding_bound (n o : Nat) (gs : List Gate)
    (hw : wellFormed n gs) (ho : o < n+gs.length) :
    (encodeCircuit n o gs).length ≤ 2*(n+gs.length)+3+gs.length*(2*(n+gs.length)+7) := by
  have hb := gates_encoding_bound gs n hw
  simp [encodeCircuit, encodeNat]; omega

end ProjectedCensusFV8C

#print axioms ProjectedCensusFV8C.size_pos
#print axioms ProjectedCensusFV8C.compile_length
#print axioms ProjectedCensusFV8C.bounded_mono
#print axioms ProjectedCensusFV8C.compile_valid
#print axioms ProjectedCensusFV8C.run_preserves
#print axioms ProjectedCensusFV8C.eval_congr
#print axioms ProjectedCensusFV8C.compile_eval
#print axioms ProjectedCensusFV8C.eval_and
#print axioms ProjectedCensusFV8C.eval_or
#print axioms ProjectedCensusFV8C.eval_xor
#print axioms ProjectedCensusFV8C.guard_eval
#print axioms ProjectedCensusFV8C.guard_size
#print axioms ProjectedCensusFV8C.parity_eval
#print axioms ProjectedCensusFV8C.row_eval
#print axioms ProjectedCensusFV8C.parity_size
#print axioms ProjectedCensusFV8C.row_size
#print axioms ProjectedCensusFV8C.valid_eval
#print axioms ProjectedCensusFV8C.output_eval
#print axioms ProjectedCensusFV8C.output_unique
#print axioms ProjectedCensusFV8C.invalid_rejected
#print axioms ProjectedCensusFV8C.output_size
#print axioms ProjectedCensusFV8C.batch_valid
#print axioms ProjectedCensusFV8C.batch_length
#print axioms ProjectedCensusFV8C.batch_wires_valid
#print axioms ProjectedCensusFV8C.batch_eval
#print axioms ProjectedCensusFV8C.guard_bounded
#print axioms ProjectedCensusFV8C.parity_bounded
#print axioms ProjectedCensusFV8C.output_bounded
#print axioms ProjectedCensusFV8C.nat_roundtrip
#print axioms ProjectedCensusFV8C.gate_roundtrip
#print axioms ProjectedCensusFV8C.gates_roundtrip
#print axioms ProjectedCensusFV8C.gate_encoding_bound
#print axioms ProjectedCensusFV8C.gates_encoding_bound
#print axioms ProjectedCensusFV8C.circuit_roundtrip
#print axioms ProjectedCensusFV8C.circuit_encoding_bound
