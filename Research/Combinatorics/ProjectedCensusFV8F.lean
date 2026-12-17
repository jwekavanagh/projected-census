module
public import Research.Combinatorics.ProjectedCensusFV8E

/-! Concrete small/large census guards and their projected semantics. -/
@[expose] public section
namespace ProjectedCensusFV8F
open ProjectedCensusFV8 ProjectedCensusFV8B ProjectedCensusFV8C ProjectedCensusFV8D ProjectedCensusFV8E

-- All projected blocks are MSB first. This is an explicit interface choice.
def bitsAt (r : Nat → Bool) (a : Nat) : Nat → List Bool
  | 0 => []
  | k+1 => r a :: bitsAt r (a+1) k

theorem bits_length (r : Nat → Bool) (a k : Nat) : (bitsAt r a k).length=k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => simp [bitsAt,ih]

def msbValue : List Bool → Nat
  | [] => 0
  | x::xs => (if x then 2^xs.length else 0) + msbValue xs

theorem msb_range (xs : List Bool) : msbValue xs < 2^xs.length := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    cases x <;> simp [msbValue,pow_succ] <;> omega

theorem msb_injective (xs ys : List Bool) (hl : xs.length=ys.length)
    (hv : msbValue xs=msbValue ys) : xs=ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      have hlen : xs.length=ys.length := by simpa using hl
      have hx := msb_range xs
      have hy := msb_range ys
      rw [← hlen] at hy
      cases x <;> cases y <;> simp [msbValue,← hlen] at hv
      · exact congrArg (List.cons false) (ih ys hlen hv)
      · omega
      · omega
      · exact congrArg (List.cons true) (ih ys hlen (by omega))

-- Little-endian codes already have a verified round trip in FV8-D.
theorem msb_snoc (xs : List Bool) (x : Bool) :
    msbValue (xs++[x]) = 2*msbValue xs + (if x then 1 else 0) := by
  induction xs with
  | nil => cases x <;> rfl
  | cons y ys ih =>
    cases y <;> simp [msbValue,ih,pow_succ] <;> omega

theorem msb_reverse (xs : List Bool) : msbValue xs.reverse=codeValue xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons,msb_snoc,ih]
    simp [codeValue,Nat.add_comm]

def cutoffCode (p c : Nat) : Option (List Bool) :=
  if c < 2^p then some (indexCode p c).reverse else none

theorem cutoff_code_spec (p c : Nat) (h : c ≤ 2^p) :
    match cutoffCode p c with
    | none => c=2^p
    | some bs => bs.length=p ∧ msbValue bs=c := by
  by_cases hc : c < 2^p
  · simp [cutoffCode,hc,index_width,msb_reverse,index_roundtrip p c hc]
  · simp [cutoffCode,hc,show c=2^p by omega]

-- Equality of complete witness blocks, not just a single representative bit.
def equalBlock (a b : Nat) : Nat → Expr
  | 0 => .const true
  | k+1 => andE (notE (xorE (.input a) (.input b))) (equalBlock (a+1) (b+1) k)

theorem equal_block_eval (r : Nat → Bool) (a b k : Nat) :
    eval r (equalBlock a b k)=true ↔ bitsAt r a k=bitsAt r b k := by
  induction k generalizing a b with
  | zero => simp [equalBlock,eval,bitsAt]
  | succ k ih =>
    cases ha : r a <;> cases hb : r b <;>
      simp [equalBlock,notE,eval_and,eval_xor,eval,bitsAt,ha,hb,ih]

theorem equal_block_size (a b k : Nat) : size (equalBlock a b k)=1+6*k := by
  induction k generalizing a b with
  | zero => rfl
  | succ k ih => simp [equalBlock,andE,notE,xorE,size,ih]; omega

theorem equal_block_bounded (N a b k : Nat) (ha : a+k ≤ N) (hb : b+k ≤ N) :
    bounded N (equalBlock a b k) := by
  induction k generalizing a b with
  | zero => trivial
  | succ k ih =>
    change ((a < N ∧ b < N) ∧ True) ∧ bounded N (equalBlock (a+1) (b+1) k)
    exact ⟨⟨⟨by omega,by omega⟩,trivial⟩,ih _ _ (by omega) (by omega)⟩

def pairsAt (a b : Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | k+1 => (a,b)::pairsAt (a+1) (b+1) k

theorem pairs_length (a b k : Nat) : (pairsAt a b k).length=k := by
  induction k generalizing a b with
  | zero => rfl
  | succ k ih => simp [pairsAt,ih]

theorem pairs_bounded (N a b k : Nat) (ha : a+k ≤ N) (hb : b+k ≤ N) :
    ∀ z ∈ pairsAt a b k, z.1 < N ∧ z.2 < N := by
  induction k generalizing a b with
  | zero => simp [pairsAt]
  | succ k ih =>
    intro z hz
    rcases List.mem_cons.mp hz with he | ht
    · subst z; exact ⟨by omega,by omega⟩
    · exact ih (a+1) (b+1) (by omega) (by omega) z ht

theorem lex_pairs_value (r : Nat → Bool) (a b k : Nat) :
    lexLess r (pairsAt a b k)=true ↔ msbValue (bitsAt r a k) < msbValue (bitsAt r b k) := by
  induction k generalizing a b with
  | zero => simp [lexLess,pairsAt,bitsAt,msbValue]
  | succ k ih =>
    have ha := msb_range (bitsAt r (a+1) k)
    have hb := msb_range (bitsAt r (b+1) k)
    rw [bits_length] at ha hb
    cases h1 : r a <;> cases h2 : r b <;>
      simp [lexLess,pairsAt,bitsAt,msbValue,bits_length,h1,h2,ih] <;> omega

-- A cutoff of 2^p uses no cutoff constraint; c=0 accepts no labels.
def belowBits (a : Nat) : List Bool → Expr
  | [] => .const false
  | x::xs => if x then orE (notE (.input a)) (belowBits (a+1) xs)
                    else andE (notE (.input a)) (belowBits (a+1) xs)

theorem below_bits_eval (r : Nat → Bool) (a : Nat) (bs : List Bool) :
    eval r (belowBits a bs)=true ↔ msbValue (bitsAt r a bs.length) < msbValue bs := by
  induction bs generalizing a with
  | nil => simp [belowBits,eval,bitsAt,msbValue]
  | cons x xs ih =>
    have ha := msb_range (bitsAt r (a+1) xs.length)
    have hx := msb_range xs
    rw [bits_length] at ha
    cases x <;> cases h : r a <;>
      simp [belowBits,notE,eval_and,eval_or,eval_xor,eval,bitsAt,msbValue,bits_length,h,ih] <;> omega

theorem below_bits_size (a : Nat) (bs : List Bool) : size (belowBits a bs)=1+4*bs.length := by
  induction bs generalizing a with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [belowBits,andE,orE,notE,xorE,size,ih] <;> omega

theorem below_bits_bounded (N a : Nat) (bs : List Bool) (h : a+bs.length ≤ N) :
    bounded N (belowBits a bs) := by
  induction bs generalizing a with
  | nil => trivial
  | cons x xs ih =>
    have ht := ih (a+1) (by simp at h; omega)
    have ha : a < N := by simp at h; omega
    cases x <;> exact ⟨⟨ha,trivial⟩,ht⟩

def cutoffGuard (a p c : Nat) : Expr :=
  match cutoffCode p c with
  | none => .const true
  | some bs => belowBits a bs

theorem cutoff_guard_eval (r : Nat → Bool) (a p c : Nat) (hc : c ≤ 2^p) :
    eval r (cutoffGuard a p c)=true ↔ msbValue (bitsAt r a p) < c := by
  have hs := cutoff_code_spec p c hc
  cases he : cutoffCode p c with
  | none =>
    rw [he] at hs
    have h := msb_range (bitsAt r a p)
    rw [bits_length] at h
    have hc' : c = 2^p := hs
    have h' : msbValue (bitsAt r a p) < c := by rw [hc']; exact h
    rw [cutoffGuard,he]
    exact iff_of_true rfl h'
  | some bs =>
    rw [he] at hs
    simp only [cutoffGuard,he,below_bits_eval,hs.1,hs.2]

theorem cutoff_guard_size (a p c : Nat) (hc : c ≤ 2^p) : size (cutoffGuard a p c) ≤ 1+4*p := by
  have hs := cutoff_code_spec p c hc
  cases he : cutoffCode p c with
  | none => simp [cutoffGuard,he,size]
  | some bs => rw [he] at hs; simp [cutoffGuard,he,below_bits_size,hs.1]

theorem cutoff_guard_bounded (N a p c : Nat) (hc : c ≤ 2^p) (ha : a+p ≤ N) :
    bounded N (cutoffGuard a p c) := by
  have hs := cutoff_code_spec p c hc
  cases he : cutoffCode p c with
  | none => simp [cutoffGuard,he,bounded]
  | some bs =>
    rw [he] at hs
    rw [cutoffGuard,he]
    exact below_bits_bounded N a bs (by rw [hs.1]; exact ha)

-- Affine projection rows refer only to private witness inputs, not gate outputs.
def shiftRow (k : Nat) (row : Row) : Row := ⟨row.constant,row.wires.map (fun j => k+j)⟩

theorem parity_shift (r : Nat → Bool) (k : Nat) (js : List Nat) :
    parity r (js.map (fun j => k+j)) = parity (fun j => r (k+j)) js := by
  induction js with
  | nil => rfl
  | cons j js ih => simp [parity,ih]

def projectionEq (a k : Nat) : List Row → Expr
  | [] => .const true
  | row::rows => andE (notE (xorE (.input a) (rowExpr (shiftRow k row)))) (projectionEq (a+1) k rows)

theorem projection_eq_eval (r : Nat → Bool) (a k : Nat) (rows : List Row) :
    eval r (projectionEq a k rows)=true ↔
    bitsAt r a rows.length = rows.map (rowValue (fun j => r (k+j))) := by
  induction rows generalizing a with
  | nil => simp [projectionEq,eval,bitsAt]
  | cons row rows ih =>
    have hr : eval r (rowExpr (shiftRow k row))=rowValue (fun j => r (k+j)) row := by
      simp [row_eval,rowValue,shiftRow,parity_shift]
    cases ha : r a <;> cases hb : rowValue (fun j => r (k+j)) row <;>
      simp [projectionEq,notE,eval_and,eval_xor,eval,hr,bitsAt,ha,hb,ih]

theorem projection_eq_size (a k n : Nat) (rows : List Row)
    (h : ∀ row ∈ rows, row.wires.length ≤ n) : size (projectionEq a k rows) ≤ 1+rows.length*(2*n+8) := by
  induction rows generalizing a with
  | nil => simp [projectionEq,size]
  | cons row rows ih =>
    have hr := h row (by simp)
    have ht := ih (a+1) (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [projectionEq,andE,notE,xorE,size,row_size,shiftRow,List.length_map,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem projection_eq_bounded (N a k n : Nat) (rows : List Row)
    (ha : a+rows.length ≤ N) (hk : k+n ≤ N)
    (h : ∀ row ∈ rows, ∀ j ∈ row.wires, j < n) : bounded N (projectionEq a k rows) := by
  induction rows generalizing a with
  | nil => trivial
  | cons row rows ih =>
    have hr : bounded N (rowExpr (shiftRow k row)) := by
      refine ⟨trivial,parity_bounded N _ ?_⟩
      intro j hj
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hj
      have hh := h row (by simp) t ht
      omega
    simp only [List.length_cons] at ha
    have ha' : a+1+rows.length ≤ N := by omega
    change ((a < N ∧ bounded N (rowExpr (shiftRow k row))) ∧ True) ∧
      bounded N (projectionEq (a+1) k rows)
    exact ⟨⟨⟨by omega,hr⟩,trivial⟩,ih (a+1) ha' (fun x hx => h x (List.mem_cons_of_mem _ hx))⟩

-- Linear-size conjunction of concrete generated constraints.
def allExpr : List Expr → Expr
  | [] => .const true
  | e::es => andE e (allExpr es)

theorem all_expr_eval (r : Nat → Bool) (es : List Expr) :
    eval r (allExpr es)=true ↔ ∀ e ∈ es, eval r e=true := by
  induction es with
  | nil => simp [allExpr,eval]
  | cons e es ih => simp [allExpr,eval_and,Bool.and_eq_true,ih]

theorem all_expr_bounded (N : Nat) (es : List Expr) (h : ∀ e ∈ es, bounded N e) : bounded N (allExpr es) := by
  induction es with
  | nil => trivial
  | cons e es ih => exact ⟨h e (by simp),ih (fun x hx => h x (List.mem_cons_of_mem _ hx))⟩

theorem all_expr_size (M : Nat) (es : List Expr) (h : ∀ e ∈ es, size e ≤ M) :
    size (allExpr es) ≤ 1+es.length*(M+1) := by
  induction es with
  | nil => simp [allExpr,size]
  | cons e es ih =>
    have he := h e (by simp)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [allExpr,andE,size,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

def allIndex (b : Nat) (f : Nat → Expr) := allExpr ((List.range b).map f)

theorem all_index_eval (r : Nat → Bool) (b : Nat) (f : Nat → Expr) :
    eval r (allIndex b f)=true ↔ ∀ i < b, eval r (f i)=true := by
  rw [allIndex,all_expr_eval]
  constructor
  · intro h i hi; exact h _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)
  · intro h e he; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he; exact h i (List.mem_range.mp hi)

theorem all_index_bounded (N b : Nat) (f : Nat → Expr) (h : ∀ i < b, bounded N (f i)) : bounded N (allIndex b f) := by
  apply all_expr_bounded
  intro e he
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
  exact h i (List.mem_range.mp hi)

theorem all_index_size (b M : Nat) (f : Nat → Expr) (h : ∀ i < b, size (f i) ≤ M) : size (allIndex b f) ≤ 1+b*(M+1) := by
  have hb : ∀ e ∈ (List.range b).map f, size e ≤ M := by
    intro e he; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he; exact h i (List.mem_range.mp hi)
  simpa [allIndex] using all_expr_size M _ hb

-- The prefix has b blocks of width p, in sorted MSB order. Each private
-- verifier block has span=n+g wires, of which its first n are input bits.
def orderAt (b p i : Nat) : Expr :=
  if i+1 < b then lexGuard (pairsAt (i*p) ((i+1)*p) p) else .const true

def ascendingAt (r : Nat → Bool) (b p i : Nat) : Prop :=
  i+1 < b → msbValue (bitsAt r (i*p) p) < msbValue (bitsAt r ((i+1)*p) p)

theorem order_at_eval (r : Nat → Bool) (b p i : Nat) : eval r (orderAt b p i)=true ↔ ascendingAt r b p i := by
  by_cases h : i+1 < b
  · simp [orderAt,ascendingAt,h,lex_guard_eval,lex_pairs_value]
  · simp [orderAt,ascendingAt,h,eval]

theorem order_at_size (b p i : Nat) : size (orderAt b p i) ≤ 1+12*p := by
  by_cases h : i+1 < b <;> simp [orderAt,h,lex_guard_size,pairs_length,size]

theorem order_at_bounded (N b p i : Nat) (hN : b*p ≤ N) : bounded N (orderAt b p i) := by
  by_cases h : i+1 < b
  · rw [orderAt,if_pos h]
    apply lex_guard_bounded
    apply pairs_bounded
    · have hm := Nat.mul_le_mul_right p (show i+1 ≤ b by omega)
      rw [Nat.add_mul,Nat.one_mul] at hm
      omega
    · have hm := Nat.mul_le_mul_right p (show i+1+1 ≤ b by omega)
      rw [Nat.add_mul,Nat.one_mul] at hm
      omega
  · simp [orderAt,h,bounded]

def smallGuard (b n span : Nat) : Expr := allIndex b (fun i =>
  andE (orderAt b n i) (equalBlock (i*n) (b*n+i*span) n))

def largeGuard (b span c : Nat) (rows : List Row) : Expr := allIndex b (fun i =>
  andE (orderAt b rows.length i) (andE (cutoffGuard (i*rows.length) rows.length c)
    (projectionEq (i*rows.length) (b*rows.length+i*span) rows)))

def smallSpec (r : Nat → Bool) (b n span : Nat) : Prop := ∀ i < b,
  ascendingAt r b n i ∧ bitsAt r (i*n) n = bitsAt r (b*n+i*span) n

def largeSpec (r : Nat → Bool) (b span c : Nat) (rows : List Row) : Prop := ∀ i < b,
  ascendingAt r b rows.length i ∧ msbValue (bitsAt r (i*rows.length) rows.length) < c ∧
    bitsAt r (i*rows.length) rows.length = rows.map (rowValue (fun j => r (b*rows.length+i*span+j)))

theorem small_guard_eval (r : Nat → Bool) (b n span : Nat) : eval r (smallGuard b n span)=true ↔ smallSpec r b n span := by
  simp only [smallGuard,all_index_eval,eval_and,Bool.and_eq_true,order_at_eval,equal_block_eval,smallSpec]

theorem large_guard_eval (r : Nat → Bool) (b span c : Nat) (rows : List Row) (hc : c ≤ 2^rows.length) :
    eval r (largeGuard b span c rows)=true ↔ largeSpec r b span c rows := by
  simp only [largeGuard,all_index_eval,eval_and,Bool.and_eq_true,order_at_eval,cutoff_guard_eval _ _ _ _ hc,projection_eq_eval,largeSpec,Nat.add_assoc]

theorem small_guard_size (b n span : Nat) : size (smallGuard b n span) ≤ 1+b*(4+18*n) := by
  have h := all_index_size b (3+18*n) (fun i => andE (orderAt b n i) (equalBlock (i*n) (b*n+i*span) n)) (by
    intro i hi
    have ho := order_at_size b n i
    simp only [andE,size,equal_block_size]
    omega)
  simpa only [smallGuard,show 3+18*n+1=4+18*n by omega] using h

theorem large_guard_size (b span c n : Nat) (rows : List Row) (hc : c ≤ 2^rows.length)
    (hr : ∀ row ∈ rows, row.wires.length ≤ n) : size (largeGuard b span c rows) ≤ 1+b*(6+rows.length*(2*n+24)) := by
  have h := all_index_size b (5+rows.length*(2*n+24)) (fun i => andE (orderAt b rows.length i)
    (andE (cutoffGuard (i*rows.length) rows.length c) (projectionEq (i*rows.length) (b*rows.length+i*span) rows))) (by
      intro i hi
      have h1 := order_at_size b rows.length i
      have h2 := cutoff_guard_size (i*rows.length) rows.length c hc
      have h3 := projection_eq_size (i*rows.length) (b*rows.length+i*span) n rows hr
      simp only [andE,size]
      nlinarith)
  simpa only [largeGuard,show 5+rows.length*(2*n+24)+1=6+rows.length*(2*n+24) by omega] using h

theorem block_end (b p i : Nat) (hi : i < b) : i*p+p ≤ b*p := by
  have h := Nat.mul_le_mul_right p (show i+1 ≤ b by omega)
  simpa [Nat.add_mul] using h

theorem small_guard_bounded (b n span : Nat) (hn : n ≤ span) : bounded (b*n+b*span) (smallGuard b n span) := by
  apply all_index_bounded
  intro i hi
  have h1 := block_end b n i hi
  have h2 := block_end b span i hi
  exact ⟨order_at_bounded _ _ _ _ (by omega),equal_block_bounded _ _ _ _ (by omega) (by omega)⟩

theorem large_guard_bounded (b span c n : Nat) (rows : List Row) (hc : c ≤ 2^rows.length)
    (hn : n ≤ span) (hr : ∀ row ∈ rows, ∀ j ∈ row.wires, j < n) :
    bounded (b*rows.length+b*span) (largeGuard b span c rows) := by
  apply all_index_bounded
  intro i hi
  have h1 := block_end b rows.length i hi
  have h2 := block_end b span i hi
  exact ⟨order_at_bounded _ _ _ _ (by omega),cutoff_guard_bounded _ _ _ _ hc (by omega),
    projection_eq_bounded _ _ _ n _ (by omega) (by omega) hr⟩

-- Concrete guard substitution into the verified CNF compiler. Existential
-- guard-auxiliary extension for every fixed base assignment, not yet an
-- independently constructed list of all private witness extensions.
theorem small_query_correct (b n o : Nat) (gs : List Gate) (w : List Bool)
    (hl : w.length=b*n+b*(n+gs.length)) (hw : wellFormed n gs) (ho : o < n+gs.length) :
    (∃ r : Nat → Bool, agrees r w ∧ cnfSat r (censusQuery (b*n) b n o gs (smallGuard b n (n+gs.length)))) ↔
    (∀ i < b, cnfSat (fun j => readWire w (b*n+i*(n+gs.length)+j)) (circuitCNF n o gs)) ∧
    smallSpec (readWire w) b n (n+gs.length) := by
  have he : bounded w.length (smallGuard b n (n+gs.length)) := by rw [hl]; exact small_guard_bounded _ _ _ (by omega)
  rw [census_query_projected _ _ _ _ _ _ _ hl hw ho he,small_guard_eval]

theorem large_query_correct (b n o c : Nat) (gs : List Gate) (rows : List Row) (w : List Bool)
    (hl : w.length=b*rows.length+b*(n+gs.length)) (hw : wellFormed n gs) (ho : o < n+gs.length)
    (hc : c ≤ 2^rows.length) (hr : ∀ row ∈ rows, ∀ j ∈ row.wires, j < n) :
    (∃ r : Nat → Bool, agrees r w ∧ cnfSat r (censusQuery (b*rows.length) b n o gs (largeGuard b (n+gs.length) c rows))) ↔
    (∀ i < b, cnfSat (fun j => readWire w (b*rows.length+i*(n+gs.length)+j)) (circuitCNF n o gs)) ∧
    largeSpec (readWire w) b (n+gs.length) c rows := by
  have he : bounded w.length (largeGuard b (n+gs.length) c rows) := by rw [hl]; exact large_guard_bounded _ _ _ n _ hc (by omega) hr
  rw [census_query_projected _ _ _ _ _ _ _ hl hw ho he,large_guard_eval _ _ _ _ _ hc]

-- Explicit block assignment with no division by a possibly zero span.
def fillBlocks (span : Nat) : Nat → (Nat → Nat → Bool) → Nat → Bool
  | 0, _, _ => false
  | b+1, f, j => if j < span then f 0 j else fillBlocks span b (fun i => f (i+1)) (j-span)

theorem fill_blocks_at (span b : Nat) (f : Nat → Nat → Bool) (i j : Nat) (hi : i < b) (hj : j < span) :
    fillBlocks span b f (i*span+j)=f i j := by
  induction b generalizing i f with
  | zero => omega
  | succ b ih =>
    cases i with
    | zero => simp [fillBlocks,hj]
    | succ i =>
      have he : (i+1)*span+j=i*span+j+span := by ring
      rw [he,fillBlocks,if_neg (by omega)]
      have hs : i*span+j+span-span=i*span+j := by omega
      rw [hs,ih (fun t => f (t+1)) i (by omega)]

def assemble (p b span : Nat) (z : Nat → Bool) (f : Nat → Nat → Bool) (j : Nat) : Bool :=
  if j < p then z j else fillBlocks span b f (j-p)

theorem assemble_prefix (p b span : Nat) (z : Nat → Bool) (f : Nat → Nat → Bool) (j : Nat) (hj : j < p) :
    assemble p b span z f j=z j := by simp [assemble,hj]

theorem assemble_block (p b span : Nat) (z : Nat → Bool) (f : Nat → Nat → Bool) (i j : Nat) (hi : i < b) (hj : j < span) :
    assemble p b span z f (p+i*span+j)=f i j := by
  rw [assemble,if_neg (by omega)]
  have he : p+i*span+j-p=i*span+j := by omega
  rw [he,fill_blocks_at _ _ _ _ _ hi hj]

-- Canonical ordering: adjacent inequalities imply all earlier values are
-- smaller; two sorted lists with the same set of values coincide.
theorem adjacent_strict (f : Nat → Nat) (b : Nat) (h : ∀ i, i+1 < b → f i < f (i+1))
    (i j : Nat) (hij : i < j) (hj : j < b) : f i < f j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases he : i=j
    · subst i; exact h j hj
    · exact lt_trans (ih (by omega) (by omega)) (h j hj)

theorem sorted_list_unique (xs ys : List Nat) (hx : xs.Pairwise (· < ·)) (hy : ys.Pairwise (· < ·))
    (h : ∀ x, x ∈ xs ↔ x ∈ ys) : xs=ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => have := (h y).mpr (by simp); simp at this
  | cons x xs ih =>
    cases ys with
    | nil => have := (h x).mp (by simp); simp at this
    | cons y ys =>
      obtain ⟨hxl,hxt⟩ := List.pairwise_cons.mp hx
      obtain ⟨hyl,hyt⟩ := List.pairwise_cons.mp hy
      have he : x=y := by
        by_contra hn
        have hxy : x ∈ ys := by
          rcases List.mem_cons.mp ((h x).mp (by simp)) with e | e
          · exact False.elim (hn e)
          · exact e
        have hyx : y ∈ xs := by
          rcases List.mem_cons.mp ((h y).mpr (by simp)) with e | e
          · exact False.elim (hn e.symm)
          · exact e
        have := hxl y hyx
        have := hyl x hxy
        omega
      subst y
      apply congrArg (List.cons x)
      apply ih ys hxt hyt
      intro z
      constructor
      · intro hz
        rcases List.mem_cons.mp ((h z).mp (List.mem_cons_of_mem _ hz)) with e | e
        · have := hxl z hz; omega
        · exact e
      · intro hz
        rcases List.mem_cons.mp ((h z).mpr (List.mem_cons_of_mem _ hz)) with e | e
        · have := hyl z hz; omega
        · exact e


-- Canonical tuple of values from the actual projected prefix.
def tupleValues : Nat → (Nat → Nat) → List Nat
  | 0, _ => []
  | b+1, f => f 0 :: tupleValues b (fun i => f (i+1))

theorem tuple_values_mem (b : Nat) (f : Nat → Nat) (x : Nat) :
    x ∈ tupleValues b f ↔ ∃ i < b, f i=x := by
  induction b generalizing f with
  | zero => simp [tupleValues]
  | succ b ih =>
    simp only [tupleValues,List.mem_cons,ih]
    constructor
    · rintro (he | ⟨i,hi,he⟩)
      · exact ⟨0,by omega,he.symm⟩
      · exact ⟨i+1,by omega,he⟩
    · rintro ⟨i,hi,he⟩
      cases i with
      | zero => exact Or.inl he.symm
      | succ i => exact Or.inr ⟨i,by omega,he⟩

theorem tuple_values_sorted (b : Nat) (f : Nat → Nat)
    (h : ∀ i, i+1 < b → f i < f (i+1)) : (tupleValues b f).Pairwise (· < ·) := by
  induction b generalizing f with
  | zero => simp [tupleValues]
  | succ b ih =>
    apply List.pairwise_cons.mpr
    constructor
    · intro x hx
      obtain ⟨i,hi,he⟩ := (tuple_values_mem b (fun i => f (i+1)) x).mp hx
      rw [← he]
      exact adjacent_strict f (b+1) h 0 (i+1) (by omega) (by omega)
    · apply ih
      intro i hi
      exact h (i+1) (by omega)

def projectedValues (r : Nat → Bool) (b p : Nat) : List Nat :=
  tupleValues b (fun i => msbValue (bitsAt r (i*p) p))

theorem projected_values_sorted (r : Nat → Bool) (b p : Nat)
    (h : ∀ i < b, ascendingAt r b p i) : (projectedValues r b p).Pairwise (· < ·) := by
  apply tuple_values_sorted
  intro i hi
  exact h i (by omega) hi

theorem canonical_projected_values (r s : Nat → Bool) (b p : Nat)
    (hr : ∀ i < b, ascendingAt r b p i) (hs : ∀ i < b, ascendingAt s b p i)
    (h : ∀ x, x ∈ projectedValues r b p ↔ x ∈ projectedValues s b p) :
    projectedValues r b p = projectedValues s b p := by
  exact sorted_list_unique _ _ (projected_values_sorted r b p hr) (projected_values_sorted s b p hs) h

-- Per-copy witness extension. A supplied accepting input can always be
-- extended to a private gate block, simultaneously for all copies.
def witnessLayout (p b n : Nat) (gs : List Gate) (z : Nat → Bool) (ws : Nat → List Bool) : Nat → Bool :=
  assemble p b (n+gs.length) z (fun i => readWire (run (ws i) gs))

theorem witness_layout_accepts (p b n o : Nat) (gs : List Gate) (z : Nat → Bool) (ws : Nat → List Bool)
    (hw : wellFormed n gs) (ho : o < n+gs.length)
    (hl : ∀ i < b, (ws i).length=n) (ha : ∀ i < b, readWire (run (ws i) gs) o=true) :
    ∀ i < b, cnfSat (fun j => witnessLayout p b n gs z ws (p+i*(n+gs.length)+j)) (circuitCNF n o gs) := by
  intro i hi
  let w := ws i
  let u := run w gs
  let r := fun j => witnessLayout p b n gs z ws (p+i*(n+gs.length)+j)
  have hlen : w.length=n := hl i hi
  have hu : u.length=n+gs.length := by simp [u,run_length,hlen]
  have hag : agrees r u := by
    intro j hj
    exact assemble_block p b _ z (fun t => readWire (run (ws t) gs)) i j hi (by omega)
  have hpre : agrees r w := by
    intro j hj
    have hj' : j < u.length := by omega
    exact (hag j hj').trans (run_preserves w gs j hj)
  have hform : wellFormed w.length gs := by rw [hlen]; exact hw
  have hc := (local_cnf_correct r w gs o hform hpre).mpr ⟨hag,(hag o (by omega)).trans (ha i hi)⟩
  simpa only [hlen] using hc

-- Bound the actual query using the generated guard size, rather than an
-- assumed guard-size oracle. The bounds are polynomial in supplied widths,
-- verifier size, number of copies and maximum row support size.
def queryEnvelope (p b n g S : Nat) : Nat :=
  let N := p+b*(n+g)+S
  N+2+(b*(4*g+1)+4*S+1)*(5+3*(N+2))

theorem query_envelope_mono (p b n g S T : Nat) (h : S ≤ T) :
    queryEnvelope p b n g S ≤ queryEnvelope p b n g T := by
  unfold queryEnvelope
  dsimp only
  have h1 : b*(4*g+1)+4*S+1 ≤ b*(4*g+1)+4*T+1 := by omega
  have h2 : 5+3*(p+b*(n+g)+S+2) ≤ 5+3*(p+b*(n+g)+T+2) := by omega
  have hm := Nat.mul_le_mul h1 h2
  omega

theorem small_query_bound (b n o : Nat) (gs : List Gate) (hw : wellFormed n gs) (ho : o < n+gs.length) :
    let e := smallGuard b n (n+gs.length)
    (encodeCNF (b*n+b*(n+gs.length)+size e) (censusQuery (b*n) b n o gs e)).length ≤
      queryEnvelope (b*n) b n gs.length (1+b*(4+18*n)) := by
  dsimp only
  have he := small_guard_bounded b n (n+gs.length) (by omega)
  have h := census_query_encoding_bound (b*n) b n o gs _ hw ho he
  exact le_trans h (query_envelope_mono _ _ _ _ _ _ (small_guard_size b n (n+gs.length)))

theorem large_query_bound (b n o c : Nat) (gs : List Gate) (rows : List Row)
    (hw : wellFormed n gs) (ho : o < n+gs.length) (hc : c ≤ 2^rows.length)
    (hr : ∀ row ∈ rows, ∀ j ∈ row.wires, j < n) (hs : ∀ row ∈ rows, row.wires.length ≤ n) :
    let e := largeGuard b (n+gs.length) c rows
    (encodeCNF (b*rows.length+b*(n+gs.length)+size e) (censusQuery (b*rows.length) b n o gs e)).length ≤
      queryEnvelope (b*rows.length) b n gs.length (1+b*(6+rows.length*(2*n+24))) := by
  dsimp only
  have he := large_guard_bounded b (n+gs.length) c n rows hc (by omega) hr
  have h := census_query_encoding_bound (b*rows.length) b n o gs _ hw ho he
  exact le_trans h (query_envelope_mono _ _ _ _ _ _ (large_guard_size b (n+gs.length) c n rows hc hs))


-- Equality of canonical numeric tuples implies equality of every fixed-width
-- projected block, including leading zeroes.
theorem tuple_values_pointwise (b : Nat) (f g : Nat → Nat) (h : tupleValues b f=tupleValues b g) :
    ∀ i < b, f i=g i := by
  induction b generalizing f g with
  | zero => intro i hi; omega
  | succ b ih =>
    have hh := List.cons.inj (show f 0 :: tupleValues b (fun i => f (i+1)) =
        g 0 :: tupleValues b (fun i => g (i+1)) from h)
    intro i hi
    cases i with
    | zero => exact hh.1
    | succ i => exact ih _ _ hh.2 i (by omega)

theorem canonical_projected_blocks (r s : Nat → Bool) (b p : Nat)
    (hr : ∀ i < b, ascendingAt r b p i) (hs : ∀ i < b, ascendingAt s b p i)
    (h : ∀ x, x ∈ projectedValues r b p ↔ x ∈ projectedValues s b p) :
    ∀ i < b, bitsAt r (i*p) p=bitsAt s (i*p) p := by
  have hv := canonical_projected_values r s b p hr hs h
  intro i hi
  apply msb_injective _ _ (by simp [bits_length])
  exact tuple_values_pointwise b _ _ hv i hi

-- Convert a finite portion of a total assignment into a concrete wire list.
def baseList (N : Nat) (r : Nat → Bool) : List Bool := (List.range N).map r

theorem base_list_length (N : Nat) (r : Nat → Bool) : (baseList N r).length=N := by simp [baseList]

theorem base_list_agrees (N : Nat) (r : Nat → Bool) : agrees r (baseList N r) := by
  intro j hj
  have h : j < N := by simpa [base_list_length] using hj
  symm
  simp [baseList,readWire,List.getElem?_eq_getElem,h]

-- Every base assignment satisfying the copied verifier constraints and the
-- guard has an extension to the actual query. Preserve every base bit.
theorem query_extension (p b n o : Nat) (gs : List Gate) (e : Expr) (r0 : Nat → Bool)
    (hw : wellFormed n gs) (ho : o < n+gs.length)
    (he : bounded (p+b*(n+gs.length)) e)
    (hf : ∀ i < b, cnfSat (fun j => r0 (p+i*(n+gs.length)+j)) (circuitCNF n o gs))
    (hv : eval r0 e=true) :
    ∃ r : Nat → Bool, (∀ j < p+b*(n+gs.length), r j=r0 j) ∧ cnfSat r (censusQuery p b n o gs e) := by
  let N := p+b*(n+gs.length)
  let w := baseList N r0
  let F := copyCNF (circuitCNF n o gs) (n+gs.length) b p
  have hl : w.length=N := base_list_length N r0
  have hb : boundedCNF w.length F := by rw [hl]; exact copy_cnf_bounded _ _ _ _ (circuit_cnf_bounded n o gs hw ho)
  have ha : agrees r0 w := base_list_agrees N r0
  have hg : bounded w.length e := by rw [hl]; exact he
  have hF : cnfSat r0 F := (copy_cnf_sat r0 _ _ _ _).mpr hf
  have hG : eval (readWire w) e=true := (eval_congr e w.length r0 (readWire w) hg ha).symm.trans hv
  obtain ⟨r,hr,hq⟩ := (attach_guard_projected w F e hb hg).mpr ⟨(cnf_agrees r0 w F ha hb).mp hF,hG⟩
  refine ⟨r,?_,?_⟩
  · intro j hj
    have hj' : j < w.length := by rw [hl]; exact hj
    exact (hr j hj').trans (ha j hj').symm
  · rw [hl] at hq
    exact hq

theorem small_witness_extension (b n o : Nat) (gs : List Gate) (z : Nat → Bool) (ws : Nat → List Bool)
    (hw : wellFormed n gs) (ho : o < n+gs.length)
    (hl : ∀ i < b, (ws i).length=n) (ha : ∀ i < b, readWire (run (ws i) gs) o=true)
    (hs : smallSpec (witnessLayout (b*n) b n gs z ws) b n (n+gs.length)) :
    ∃ r : Nat → Bool, (∀ j < b*n, r j=z j) ∧ cnfSat r (censusQuery (b*n) b n o gs (smallGuard b n (n+gs.length))) := by
  let r0 := witnessLayout (b*n) b n gs z ws
  obtain ⟨r,hr,hq⟩ := query_extension (b*n) b n o gs (smallGuard b n (n+gs.length)) r0 hw ho
    (small_guard_bounded _ _ _ (by omega)) (witness_layout_accepts _ _ _ _ _ _ _ hw ho hl ha)
    ((small_guard_eval r0 _ _ _).mpr hs)
  refine ⟨r,?_,hq⟩
  intro j hj
  exact (hr j (by omega)).trans (assemble_prefix _ _ _ _ _ j hj)

theorem large_witness_extension (b n o c : Nat) (gs : List Gate) (rows : List Row) (z : Nat → Bool) (ws : Nat → List Bool)
    (hw : wellFormed n gs) (ho : o < n+gs.length) (hc : c ≤ 2^rows.length)
    (hr : ∀ row ∈ rows, ∀ j ∈ row.wires, j < n)
    (hl : ∀ i < b, (ws i).length=n) (ha : ∀ i < b, readWire (run (ws i) gs) o=true)
    (hs : largeSpec (witnessLayout (b*rows.length) b n gs z ws) b (n+gs.length) c rows) :
    ∃ r : Nat → Bool, (∀ j < b*rows.length, r j=z j) ∧ cnfSat r (censusQuery (b*rows.length) b n o gs (largeGuard b (n+gs.length) c rows)) := by
  let r0 := witnessLayout (b*rows.length) b n gs z ws
  obtain ⟨r,hr',hq⟩ := query_extension (b*rows.length) b n o gs (largeGuard b (n+gs.length) c rows) r0 hw ho
    (large_guard_bounded _ _ _ n _ hc (by omega) hr) (witness_layout_accepts _ _ _ _ _ _ _ hw ho hl ha)
    ((large_guard_eval r0 _ _ _ _ hc).mpr hs)
  refine ⟨r,?_,hq⟩
  intro j hj
  exact (hr' j (by omega)).trans (assemble_prefix _ _ _ _ _ j hj)

end ProjectedCensusFV8F

#print axioms ProjectedCensusFV8F.bits_length
#print axioms ProjectedCensusFV8F.msb_range
#print axioms ProjectedCensusFV8F.msb_injective
#print axioms ProjectedCensusFV8F.msb_snoc
#print axioms ProjectedCensusFV8F.msb_reverse
#print axioms ProjectedCensusFV8F.cutoff_code_spec
#print axioms ProjectedCensusFV8F.equal_block_eval
#print axioms ProjectedCensusFV8F.equal_block_size
#print axioms ProjectedCensusFV8F.equal_block_bounded
#print axioms ProjectedCensusFV8F.pairs_length
#print axioms ProjectedCensusFV8F.pairs_bounded
#print axioms ProjectedCensusFV8F.lex_pairs_value
#print axioms ProjectedCensusFV8F.below_bits_eval
#print axioms ProjectedCensusFV8F.below_bits_size
#print axioms ProjectedCensusFV8F.below_bits_bounded
#print axioms ProjectedCensusFV8F.cutoff_guard_eval
#print axioms ProjectedCensusFV8F.cutoff_guard_size
#print axioms ProjectedCensusFV8F.cutoff_guard_bounded
#print axioms ProjectedCensusFV8F.parity_shift
#print axioms ProjectedCensusFV8F.projection_eq_eval
#print axioms ProjectedCensusFV8F.projection_eq_size
#print axioms ProjectedCensusFV8F.projection_eq_bounded
#print axioms ProjectedCensusFV8F.all_expr_eval
#print axioms ProjectedCensusFV8F.all_expr_bounded
#print axioms ProjectedCensusFV8F.all_expr_size
#print axioms ProjectedCensusFV8F.all_index_eval
#print axioms ProjectedCensusFV8F.all_index_bounded
#print axioms ProjectedCensusFV8F.all_index_size
#print axioms ProjectedCensusFV8F.order_at_eval
#print axioms ProjectedCensusFV8F.order_at_size
#print axioms ProjectedCensusFV8F.order_at_bounded
#print axioms ProjectedCensusFV8F.small_guard_eval
#print axioms ProjectedCensusFV8F.large_guard_eval
#print axioms ProjectedCensusFV8F.small_guard_size
#print axioms ProjectedCensusFV8F.large_guard_size
#print axioms ProjectedCensusFV8F.block_end
#print axioms ProjectedCensusFV8F.small_guard_bounded
#print axioms ProjectedCensusFV8F.large_guard_bounded
#print axioms ProjectedCensusFV8F.small_query_correct
#print axioms ProjectedCensusFV8F.large_query_correct
#print axioms ProjectedCensusFV8F.fill_blocks_at
#print axioms ProjectedCensusFV8F.assemble_prefix
#print axioms ProjectedCensusFV8F.assemble_block
#print axioms ProjectedCensusFV8F.adjacent_strict
#print axioms ProjectedCensusFV8F.sorted_list_unique
#print axioms ProjectedCensusFV8F.tuple_values_mem
#print axioms ProjectedCensusFV8F.tuple_values_sorted
#print axioms ProjectedCensusFV8F.projected_values_sorted
#print axioms ProjectedCensusFV8F.canonical_projected_values
#print axioms ProjectedCensusFV8F.witness_layout_accepts
#print axioms ProjectedCensusFV8F.query_envelope_mono
#print axioms ProjectedCensusFV8F.small_query_bound
#print axioms ProjectedCensusFV8F.large_query_bound
#print axioms ProjectedCensusFV8F.tuple_values_pointwise
#print axioms ProjectedCensusFV8F.canonical_projected_blocks
#print axioms ProjectedCensusFV8F.base_list_length
#print axioms ProjectedCensusFV8F.base_list_agrees
#print axioms ProjectedCensusFV8F.query_extension
#print axioms ProjectedCensusFV8F.small_witness_extension
#print axioms ProjectedCensusFV8F.large_witness_extension
