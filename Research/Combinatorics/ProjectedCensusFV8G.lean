module
public import Research.Combinatorics.ProjectedCensusFV8F

/-! FV8-G: composed census semantics, singleton-only enumerator, and the
conditional transition/resource boundary. No balanced-projection existence
or machine-time theorem is assumed proved. -/
@[expose] public section
namespace ProjectedCensusFV8G
open ProjectedCensusFV8 ProjectedCensusFV8B ProjectedCensusFV8C ProjectedCensusFV8D ProjectedCensusFV8E ProjectedCensusFV8F

abbrev Accept (n o : Nat) (gs : List Gate) (w : List Bool) : Prop :=
  w.length = n ∧ readWire (run w gs) o = true

def Out (Q : CNF) (L : Nat) (z : List Bool) : Prop :=
  z.length = L ∧ ∃ r : Nat → Bool, agrees r z ∧ cnfSat r Q

theorem bits_congr (r s : Nat → Bool) (a k : Nat)
    (h : ∀ j < k, r (a+j) = s (a+j)) : bitsAt r a k = bitsAt s a k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    have h0 : r a=s a := by simpa using h 0 (by omega)
    have ht := ih (a+1) (by
      intro j hj
      have he : a+1+j=a+(j+1) := by omega
      rw [he]; exact h (j+1) (by omega))
    simp only [bitsAt,h0,ht]

theorem bits_read (r : Nat → Bool) (a k j : Nat) (h : j < k) :
    readWire (bitsAt r a k) j = r (a+j) := by
  induction k generalizing a j with
  | zero => omega
  | succ k ih =>
    cases j with
    | zero => simp [bitsAt,readWire]
    | succ j =>
      have he : a+1+j=a+(j+1) := by omega
      simpa [bitsAt,readWire,he] using ih (a+1) j (by omega)

theorem bits_of_list (w : List Bool) (a : Nat) : bitsAt (fun j => readWire w (j-a)) a w.length = w := by
  apply List.ext_getElem
  · exact bits_length _ _ _
  · intro j hj hw
    have h := bits_read (fun j => readWire w (j-a)) a w.length j hw
    have he : a+j-a=j := by omega
    rw [he] at h
    have read_eq (xs : List Bool) (i : Nat) (hi : i < xs.length) :
        readWire xs i = xs[i] := by
      simp [readWire, List.getElem?_eq_getElem hi]
    exact (read_eq _ _ hj).symm.trans (h.trans (read_eq _ _ hw))

theorem row_congr (n : Nat) (row : Row) (r s : Nat → Bool)
    (hr : ∀ j ∈ row.wires, j < n) (h : ∀ j < n, r j=s j) :
    rowValue r row = rowValue s row := by
  rw [← row_eval r row,← row_eval s row]
  apply eval_congr _ n _ _
  · exact ⟨trivial,parity_bounded n row.wires hr⟩
  · exact h

theorem row_map_congr (n : Nat) (rows : List Row) (r s : Nat → Bool)
    (hr : ∀ row ∈ rows, ∀ j ∈ row.wires, j < n) (h : ∀ j < n, r j=s j) :
    rows.map (rowValue r) = rows.map (rowValue s) := by
  apply List.map_congr_left
  intro row hm
  exact row_congr n row r s (hr row hm) h

-- Recover all private verifier constraints and the actual guard from a
-- satisfying assignment, not an assumed correct witness layout.
theorem query_sound (p b n o : Nat) (gs : List Gate) (e : Expr) (r : Nat → Bool)
    (hw : wellFormed n gs) (ho : o < n+gs.length)
    (he : bounded (p+b*(n+gs.length)) e)
    (hq : cnfSat r (censusQuery p b n o gs e)) :
    (∀ i < b, cnfSat (fun j => r (p+i*(n+gs.length)+j)) (circuitCNF n o gs)) ∧ eval r e=true := by
  let N := p+b*(n+gs.length)
  let w := baseList N r
  have hl : w.length=N := base_list_length N r
  have ha : agrees r w := base_list_agrees N r
  have he' : bounded w.length e := by rw [hl]; exact he
  have hh := (census_query_projected p b n o gs e w hl hw ho he').mp ⟨r,ha,hq⟩
  have hv : eval r e=true := (eval_congr e w.length r (readWire w) he' ha).trans hh.2
  refine ⟨?_,hv⟩
  have hf : cnfSat r (copyCNF (circuitCNF n o gs) (n+gs.length) b p) :=
    ((cnf_append r _ _).mp hq).1
  exact (copy_cnf_sat r _ _ _ _).mp hf

theorem local_accept (n o : Nat) (gs : List Gate) (r : Nat → Bool)
    (hw : wellFormed n gs) (ho : o < n+gs.length) (h : cnfSat r (circuitCNF n o gs)) :
    Accept n o gs (bitsAt r 0 n) := by
  let w := bitsAt r 0 n
  have hl : w.length=n := bits_length _ _ _
  have ha : agrees r w := by
    intro j hj
    symm
    simpa only [Nat.zero_add,w] using bits_read r 0 n j (by omega)
  have hw' : wellFormed w.length gs := by rw [hl]; exact hw
  have h' : cnfSat r (circuitCNF w.length o gs) := by rw [hl]; exact h
  have hc := (local_cnf_correct r w gs o hw' ha).mp h'
  exact ⟨hl,(hc.1 o (by rw [run_length,hl]; exact ho)).symm.trans hc.2⟩

def valueAt (z : List Bool) (p i : Nat) : Nat := msbValue (bitsAt (readWire z) (i*p) p)

def Ordered (z : List Bool) (b p : Nat) : Prop := ∀ i < b, ascendingAt (readWire z) b p i

def Small (n o b : Nat) (gs : List Gate) (z : List Bool) : Prop :=
  z.length=b*n ∧ Ordered z b n ∧ ∀ i < b, Accept n o gs (bitsAt (readWire z) (i*n) n)

def Large (n o b c : Nat) (gs : List Gate) (rows : List Row) (z : List Bool) : Prop :=
  z.length=b*rows.length ∧ Ordered z b rows.length ∧ ∀ i < b,
    valueAt z rows.length i < c ∧ ∃ w, Accept n o gs w ∧
      bitsAt (readWire z) (i*rows.length) rows.length = rows.map (rowValue (readWire w))

def smallQuery (n o b : Nat) (gs : List Gate) : CNF := censusQuery (b*n) b n o gs (smallGuard b n (n+gs.length))
def largeQuery (n o b c : Nat) (gs : List Gate) (rows : List Row) : CNF :=
  censusQuery (b*rows.length) b n o gs (largeGuard b (n+gs.length) c rows)

theorem prefix_blocks (z : List Bool) (r : Nat → Bool) (b p : Nat) (hl : z.length=b*p)
    (ha : agrees r z) (i : Nat) (hi : i < b) : bitsAt r (i*p) p=bitsAt (readWire z) (i*p) p := by
  apply bits_congr
  intro j hj
  have he := block_end b p i hi
  exact ha _ (by omega)

theorem shifted_bits (r : Nat → Bool) (a n : Nat) : bitsAt (fun j => r (a+j)) 0 n=bitsAt r a n := by
  have h : ∀ k t, bitsAt (fun j => r (a+j)) t k=bitsAt r (a+t) k := by
    intro k
    induction k with
    | zero => intro t; rfl
    | succ k hk => intro t; simp only [bitsAt,hk,Nat.add_assoc]
  simpa using h n 0

theorem layout_prefix (z : List Bool) (b p n : Nat) (gs : List Gate) (ws : Nat → List Bool)
    (hl : z.length=b*p) (i : Nat) (hi : i < b) :
    bitsAt (witnessLayout (b*p) b n gs (readWire z) ws) (i*p) p=bitsAt (readWire z) (i*p) p := by
  apply bits_congr
  intro j hj
  have he := block_end b p i hi
  exact assemble_prefix _ _ _ _ _ _ (by omega)

theorem layout_input (z : List Bool) (b p n : Nat) (gs : List Gate) (ws : Nat → List Bool)
    (i j : Nat) (hi : i < b) (hj : j < n) (hl : (ws i).length=n) :
    witnessLayout (b*p) b n gs (readWire z) ws (b*p+i*(n+gs.length)+j)=readWire (ws i) j := by
  exact (assemble_block _ _ _ _ _ i j hi (by omega)).trans (run_preserves (ws i) gs j (by omega))

theorem small_correspondence (n o b : Nat) (gs : List Gate) (z : List Bool)
    (hw : wellFormed n gs) (ho : o < n+gs.length) : Out (smallQuery n o b gs) (b*n) z ↔ Small n o b gs z := by
  constructor
  · rintro ⟨hl,r,ha,hq⟩
    have hh := query_sound (b*n) b n o gs _ r hw ho (small_guard_bounded _ _ _ (by omega)) hq
    have hs := (small_guard_eval r b n _).mp hh.2
    refine ⟨hl,?_,?_⟩
    · intro i hi hj
      have h := (hs i hi).1 hj
      rwa [prefix_blocks z r b n hl ha i hi,prefix_blocks z r b n hl ha (i+1) hj] at h
    · intro i hi
      have h := local_accept n o gs (fun j => r (b*n+i*(n+gs.length)+j)) hw ho (hh.1 i hi)
      rw [shifted_bits,← (hs i hi).2,prefix_blocks z r b n hl ha i hi] at h
      exact h
  · rintro ⟨hl,hs,ha⟩
    let ws := fun i => bitsAt (readWire z) (i*n) n
    let r0 := witnessLayout (b*n) b n gs (readWire z) ws
    have hspec : smallSpec r0 b n (n+gs.length) := by
      intro i hi
      refine ⟨?_,?_⟩
      · intro hj
        have h := hs i hi hj
        rw [layout_prefix z b n n gs ws hl i hi,layout_prefix z b n n gs ws hl (i+1) hj]
        exact h
      · rw [layout_prefix z b n n gs ws hl i hi]
        have h := bits_congr r0 (fun j => readWire (ws i) (j-(b*n+i*(n+gs.length)))) (b*n+i*(n+gs.length)) n (by
          intro j hj
          have he : b*n+i*(n+gs.length)+j-(b*n+i*(n+gs.length))=j := by omega
          rw [he]
          exact layout_input z b n n gs ws i j hi hj (ha i hi).1)
        have hb : bitsAt (fun j => readWire (ws i) (j-(b*n+i*(n+gs.length)))) (b*n+i*(n+gs.length)) n = ws i := by
          have hwlen : (ws i).length = n := (ha i hi).1
          have hbits := bits_of_list (ws i) (b*n+i*(n+gs.length))
          exact (congrArg (fun k => bitsAt (fun j => readWire (ws i) (j-(b*n+i*(n+gs.length)))) (b*n+i*(n+gs.length)) k) hwlen.symm).trans hbits
        exact (h.trans hb).symm
    obtain ⟨r,hr,hq⟩ := small_witness_extension b n o gs (readWire z) ws hw ho (fun i hi => (ha i hi).1) (fun i hi => (ha i hi).2) hspec
    exact ⟨hl,r,fun j hj => hr j (by omega),hq⟩

theorem large_correspondence (n o b c : Nat) (gs : List Gate) (rows : List Row) (z : List Bool)
    (hw : wellFormed n gs) (ho : o < n+gs.length) (hc : c ≤ 2^rows.length)
    (hr : ∀ row ∈ rows, ∀ j ∈ row.wires, j < n) : Out (largeQuery n o b c gs rows) (b*rows.length) z ↔ Large n o b c gs rows z := by
  classical
  let p := rows.length
  constructor
  · rintro ⟨hl,r,ha,hq⟩
    have hh := query_sound (b*p) b n o gs _ r hw ho (large_guard_bounded b _ c n rows hc (by omega) hr) hq
    have hs := (large_guard_eval r b _ c rows hc).mp hh.2
    refine ⟨hl,?_,?_⟩
    · intro i hi hj
      have h := (hs i hi).1 hj
      rwa [prefix_blocks z r b p hl ha i hi,prefix_blocks z r b p hl ha (i+1) hj] at h
    · intro i hi
      let rr : Nat → Bool := fun j => r (b*p+i*(n+gs.length)+j)
      let w := bitsAt rr 0 n
      have hw' := local_accept n o gs rr hw ho (hh.1 i hi)
      have hm := row_map_congr n rows rr (readWire w) hr (by
        intro j hj; symm; simpa [w] using bits_read rr 0 n j hj)
      have hpre := prefix_blocks z r b p hl ha i hi
      refine ⟨?_,w,hw',?_⟩
      · unfold valueAt
        rw [← hpre]
        exact (hs i hi).2.1
      · rw [← hpre,(hs i hi).2.2]; exact hm
  · rintro ⟨hl,hs,ha⟩
    let ws : Nat → List Bool := fun i => if h : i < b then Classical.choose (ha i h).2 else []
    have hws : ∀ i < b, Accept n o gs (ws i) ∧ bitsAt (readWire z) (i*p) p=rows.map (rowValue (readWire (ws i))) := by
      intro i hi
      simpa only [ws,dif_pos hi] using Classical.choose_spec (ha i hi).2
    let r0 := witnessLayout (b*p) b n gs (readWire z) ws
    have hspec : largeSpec r0 b (n+gs.length) c rows := by
      intro i hi
      have hp := layout_prefix z b p n gs ws hl i hi
      refine ⟨?_,?_,?_⟩
      · intro hj
        rw [hp,layout_prefix z b p n gs ws hl (i+1) hj]
        exact hs i hi hj
      · rw [hp]; exact (ha i hi).1
      · rw [hp,(hws i hi).2]
        apply row_map_congr n rows _ _ hr
        intro j hj
        symm
        exact layout_input z b p n gs ws i j hi hj (hws i hi).1.1
    obtain ⟨r,hpre,hq⟩ := large_witness_extension b n o c gs rows (readWire z) ws hw ho hc hr (fun i hi => (hws i hi).1.1) (fun i hi => (hws i hi).1.2) hspec
    exact ⟨hl,r,fun j hj => hpre j (by omega),hq⟩

-- Finite sets below are specifications, never enumerated by the large branch.
def word (n x : Nat) : List Bool := (indexCode n x).reverse

theorem word_length (n x : Nat) : (word n x).length=n := by simp [word,index_width]
theorem word_value (n x : Nat) (hx : x < 2^n) : msbValue (word n x)=x := by
  rw [word,msb_reverse,index_roundtrip n x hx]
theorem word_inverse (w : List Bool) : word w.length (msbValue w)=w := by
  apply msb_injective
  · exact word_length _ _
  · exact word_value _ _ (msb_range w)

def acceptedSet (n o : Nat) (gs : List Gate) : Finset Nat :=
  (Finset.range (2^n)).filter (fun x => readWire (run (word n x) gs) o=true)

theorem accepted_mem (n o : Nat) (gs : List Gate) (w : List Bool) (hl : w.length=n) :
    msbValue w ∈ acceptedSet n o gs ↔ Accept n o gs w := by
  have hr := msb_range w
  have hi := word_inverse w
  rw [hl] at hr hi
  simp [acceptedSet,Finset.mem_filter,hr,hi,hl]

def projValue (n : Nat) (rows : List Row) (x : Nat) := msbValue (rows.map (rowValue (readWire (word n x))))

def projectedSet (z : List Bool) (b p : Nat) : Finset Nat := (projectedValues (readWire z) b p).toFinset

theorem tuple_length (b : Nat) (f : Nat → Nat) : (tupleValues b f).length=b := by
  induction b generalizing f with
  | zero => rfl
  | succ b ih => simp [tupleValues,ih]

theorem projected_mem (z : List Bool) (b p x : Nat) : x ∈ projectedSet z b p ↔ ∃ i < b, valueAt z p i=x := by
  simp only [projectedSet,List.mem_toFinset,projectedValues,tuple_values_mem,valueAt]

theorem projected_card (z : List Bool) (b p : Nat) (hs : Ordered z b p) : (projectedSet z b p).card=b := by
  have h := projected_values_sorted (readWire z) b p hs
  have hn : (projectedValues (readWire z) b p).Nodup := h.imp (fun hlt => ne_of_lt hlt)
  unfold projectedSet
  rw [List.toFinset_card_of_nodup hn]
  exact tuple_length _ _

theorem small_set_correspondence (n o b : Nat) (gs : List Gate) (z : List Bool)
    (hw : wellFormed n gs) (ho : o < n+gs.length) : Out (smallQuery n o b gs) (b*n) z ↔
    z.length=b*n ∧ Ordered z b n ∧ census (acceptedSet n o gs) (projectedSet z b n) b := by
  rw [small_correspondence n o b gs z hw ho]
  constructor
  · rintro ⟨hl,hs,ha⟩
    refine ⟨hl,hs,projected_card z b n hs,?_⟩
    intro x hx
    obtain ⟨i,hi,he⟩ := (projected_mem z b n x).mp hx
    rw [← he]
    exact (accepted_mem n o gs _ (bits_length _ _ _)).mpr (ha i hi)
  · rintro ⟨hl,hs,hc⟩
    refine ⟨hl,hs,?_⟩
    intro i hi
    exact (accepted_mem n o gs _ (bits_length _ _ _)).mp (hc.2 ((projected_mem z b n _).mpr ⟨i,hi,rfl⟩))

theorem projection_range (n : Nat) (rows : List Row) (x : Nat) : projValue n rows x < 2^rows.length := by
  simpa [projValue] using msb_range (rows.map (rowValue (readWire (word n x))))

theorem large_set_correspondence (n o b c : Nat) (gs : List Gate) (rows : List Row) (z : List Bool)
    (hw : wellFormed n gs) (ho : o < n+gs.length) (hc : c ≤ 2^rows.length)
    (hr : ∀ row ∈ rows, ∀ j ∈ row.wires, j < n) : Out (largeQuery n o b c gs rows) (b*rows.length) z ↔
    z.length=b*rows.length ∧ Ordered z b rows.length ∧ largeCensus (acceptedSet n o gs) (projValue n rows) c b (projectedSet z b rows.length) := by
  rw [large_correspondence n o b c gs rows z hw ho hc hr]
  constructor
  · rintro ⟨hl,hs,ha⟩
    refine ⟨hl,hs,projected_card z b rows.length hs,?_⟩
    intro y hy
    obtain ⟨i,hi,he⟩ := (projected_mem z b rows.length y).mp hy
    obtain ⟨hlt,w,hw',hm⟩ := ha i hi
    have hwi := word_inverse w
    rw [hw'.1] at hwi
    refine ⟨he ▸ hlt,msbValue w,(accepted_mem n o gs w hw'.1).mpr hw',?_⟩
    unfold projValue
    rw [hwi,← hm]
    exact he
  · rintro ⟨hl,hs,hc'⟩
    refine ⟨hl,hs,?_⟩
    intro i hi
    obtain ⟨hlt,x,hx,he⟩ := hc'.2 _ ((projected_mem z b rows.length _).mpr ⟨i,hi,rfl⟩)
    have hx' : x < 2^n := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
    let w := word n x
    have hlen : w.length=n := word_length _ _
    have ha : Accept n o gs w := by
      apply (accepted_mem n o gs w hlen).mp
      rw [show msbValue w=x from word_value _ _ hx']; exact hx
    refine ⟨hlt,w,ha,?_⟩
    apply msb_injective
    · simp [bits_length]
    · exact he.symm

-- A canonical bit string exists for every finite in-range set. Sorting is
-- used only in the completeness proof, not by the reduction on the unknown set.
def listNat (xs : List Nat) (i : Nat) : Nat := (xs[i]?).getD 0

theorem tuple_list (xs : List Nat) : tupleValues xs.length (listNat xs)=xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change x :: tupleValues xs.length (listNat xs) = x :: xs
    rw [ih]

theorem sorted_lt_of_le (xs : List Nat) (hs : xs.Pairwise (· ≤ ·)) (hn : xs.Nodup) : xs.Pairwise (· < ·) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hh,ht⟩ := List.pairwise_cons.mp hs
    obtain ⟨hx,hn'⟩ := List.nodup_cons.mp hn
    exact List.pairwise_cons.mpr ⟨fun y hy => lt_of_le_of_ne (hh y hy) (fun he => hx (he ▸ hy)),ih ht hn'⟩

def encodeTuple (p : Nat) (xs : List Nat) : List Bool :=
  baseList (xs.length*p) (fillBlocks p xs.length (fun i j => readWire (word p (listNat xs i)) j))

theorem tuple_code_block (p : Nat) (xs : List Nat) (i : Nat) (hi : i < xs.length) :
    bitsAt (readWire (encodeTuple p xs)) (i*p) p = word p (listNat xs i) := by
  let f := fun i j => readWire (word p (listNat xs i)) j
  let r := fillBlocks p xs.length f
  have h := bits_congr (readWire (encodeTuple p xs)) (fun j => readWire (word p (listNat xs i)) (j-i*p)) (i*p) p (by
    intro j hj
    have ha := base_list_agrees (xs.length*p) r
    have hb := block_end xs.length p i hi
    have hlt : i*p+j < (baseList (xs.length*p) r).length := by rw [base_list_length]; omega
    have he : i*p+j-i*p=j := by omega
    rw [he]
    exact (ha _ hlt).symm.trans (fill_blocks_at p xs.length f i j hi hj))
  have hw : (word p (listNat xs i)).length=p := word_length _ _
  exact h.trans (by simpa only [hw] using bits_of_list (word p (listNat xs i)) (i*p))

theorem canonical_exists (T : Finset Nat) (p : Nat) (hr : ∀ x ∈ T, x < 2^p) :
    ∃ z : List Bool, z.length=T.card*p ∧ Ordered z T.card p ∧ projectedSet z T.card p=T := by
  classical
  let xs := T.sort (· ≤ ·)
  have hlen : xs.length=T.card := by simp [xs]
  have hm : ∀ x, x ∈ xs ↔ x ∈ T := by intro x; simp [xs]
  have hn : xs.Nodup := by
    dsimp [xs]
    first | exact Finset.sort_nodup _ _ | exact?
  have hle : xs.Pairwise (· ≤ ·) := by
    dsimp [xs]
    first | exact Finset.sort_sorted _ _ | exact Finset.pairwise_sort _ _ | exact?
  have hs := sorted_lt_of_le xs hle hn
  let z := encodeTuple p xs
  have hv : ∀ i < xs.length, valueAt z p i=listNat xs i := by
    intro i hi
    unfold valueAt
    rw [tuple_code_block p xs i hi]
    apply word_value
    apply hr
    apply (hm _).mp
    have hm' := (tuple_values_mem xs.length (listNat xs) (listNat xs i)).mpr ⟨i,hi,rfl⟩
    rw [tuple_list] at hm'
    exact hm'
  refine ⟨z,?_,?_,?_⟩
  · simp [z,encodeTuple,base_list_length,hlen]
  · intro i hi hj
    change valueAt z p i < valueAt z p (i+1)
    rw [hv i (by omega),hv (i+1) (by omega)]
    have hi' : i < xs.length := by omega
    have hj' : i+1 < xs.length := by omega
    have h := (List.pairwise_iff_getElem.mp hs) i (i+1) hi' hj' (by omega)
    simpa [listNat,List.getElem?_eq_getElem,hi',hj'] using h
  · ext x
    have hmem := tuple_values_mem xs.length (listNat xs) x
    rw [tuple_list] at hmem
    rw [projected_mem,← hm x,hmem]
    constructor
    · rintro ⟨i,hi,he⟩
      exact ⟨i,by omega,(hv i (by omega)).symm.trans he⟩
    · rintro ⟨i,hi,he⟩
      exact ⟨i,by omega,(hv i hi).trans he⟩

theorem canonical_unique (z w : List Bool) (b p : Nat) (hz : z.length=b*p) (hw : w.length=b*p)
    (hs : Ordered z b p) (ht : Ordered w b p) (he : projectedSet z b p=projectedSet w b p) : z=w := by
  have hblocks := canonical_projected_blocks (readWire z) (readWire w) b p hs ht (by
    intro x
    have hx : (x ∈ projectedSet z b p) ↔ (x ∈ projectedSet w b p) := by rw [he]
    simpa only [projectedSet,List.mem_toFinset] using hx)
  apply List.ext_getElem
  · omega
  · intro j hj hwj
    have hp : 0 < p := by
      by_cases h : p = 0
      · rw [h, Nat.mul_zero] at hz
        omega
      · omega
    have hi : j/p < b := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
    have hk : j%p < p := Nat.mod_lt _ hp
    have h := congrArg (fun bs => readWire bs (j%p)) (hblocks (j/p) hi)
    rw [bits_read _ _ _ _ hk,bits_read _ _ _ _ hk] at h
    have hidx : j/p*p+j%p=j := by have h' := Nat.mod_add_div j p; rw [Nat.mul_comm p (j/p)] at h'; omega
    rw [hidx] at h
    simp only [readWire,List.getElem?_eq_getElem hj,List.getElem?_eq_getElem hwj] at h
    exact h

-- The only semantic promise of the enumerator is singleton inclusion.
-- Off-promise outputs can be empty, duplicated, malformed, or false.
abbrev Enumerator := CNF → Nat → List (List Bool)
def SingletonCoverage (E : Enumerator) : Prop := ∀ Q L z, Out Q L z → (∀ w, Out Q L w → w=z) → z ∈ E Q L

def decodeReply (b p : Nat) (z : List Bool) : Option (List Nat) :=
  if z.length=b*p then some (projectedValues (readWire z) b p) else none

def extractRecords (b p c : Nat) (reply : List (List Bool)) : List (Finset Nat) :=
  retainRecords b c (reply.filterMap (decodeReply b p))

theorem extract_valid (b p c : Nat) (reply : List (List Bool)) (T : Finset Nat)
    (h : T ∈ extractRecords b p c reply) : T.card=b ∧ ∀ y ∈ T, y < c := retain_valid b c _ T h

theorem extract_complete (b p c : Nat) (reply : List (List Bool)) (z : List Bool)
    (hm : z ∈ reply) (hl : z.length=b*p) (hs : Ordered z b p)
    (hc : ∀ y ∈ projectedSet z b p, y < c) : projectedSet z b p ∈ extractRecords b p c reply := by
  let xs := projectedValues (readWire z) b p
  have hxs : xs ∈ reply.filterMap (decodeReply b p) := List.mem_filterMap.mpr ⟨z,hm,by simp [decodeReply,hl,xs]⟩
  have hok : recordOK b c xs=true := (recordOK_spec b c xs).mpr ⟨tuple_length _ _,projected_card z b p hs,fun y hy => hc y (by simpa [projectedSet,xs] using hy)⟩
  exact retain_complete b c _ xs hxs hok

theorem small_singleton (E : Enumerator) (hE : SingletonCoverage E) (n o b : Nat) (gs : List Gate)
    (hw : wellFormed n gs) (ho : o < n+gs.length) (hcard : (acceptedSet n o gs).card=b) :
    ∃ z ∈ E (smallQuery n o b gs) (b*n), Out (smallQuery n o b gs) (b*n) z ∧ projectedSet z b n=acceptedSet n o gs := by
  obtain ⟨z,hl,hs,he⟩ := canonical_exists (acceptedSet n o gs) n (fun x hx => Finset.mem_range.mp (Finset.mem_filter.mp hx).1)
  rw [hcard] at hl hs he
  have hz := (small_set_correspondence n o b gs z hw ho).mpr ⟨hl,hs,by rw [he]; exact ⟨hcard,fun _ h => h⟩⟩
  refine ⟨z,hE _ _ z hz ?_,hz,he⟩
  intro w hwo
  obtain ⟨hwl,hws,hc⟩ := (small_set_correspondence n o b gs w hw ho).mp hwo
  exact canonical_unique w z b n hwl hl hws hs ((census_unique _ _ b hcard hc).trans he.symm)

theorem critical_query_record (E : Enumerator) (hE : SingletonCoverage E) (n o D : Nat) (gs : List Gate) (rows : List Row)
    (hw : wellFormed n gs) (ho : o < n+gs.length) (hr : ∀ row ∈ rows, ∀ j ∈ row.wires, j < n)
    (hD : 0 < D) (hocc : D ≤ (occupied (acceptedSet n o gs) (projValue n rows)).card) :
    ∃ c, 0 < c ∧ c ≤ 2^rows.length ∧ ∃ T,
      largeCensus (acceptedSet n o gs) (projValue n rows) c D T ∧
      T ∈ extractRecords D rows.length c (E (largeQuery n o D c gs rows) (D*rows.length)) := by
  let S := acceptedSet n o gs
  let pi := projValue n rows
  have hrange : ∀ y ∈ occupied S pi, y < 2^rows.length := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact projection_range n rows x
  obtain ⟨c,hcp,hc,T,hT,hu⟩ := critical_cutoff S pi (2^rows.length) D hD hrange hocc
  obtain ⟨z,hl,hs,he⟩ := canonical_exists T rows.length (fun y hy => lt_of_lt_of_le (hT.2 y hy).1 hc)
  rw [hT.1] at hl hs he
  have hz := (large_set_correspondence n o D c gs rows z hw ho hc hr).mpr ⟨hl,hs,by rw [he]; exact hT⟩
  have hmem := hE _ _ z hz (by
    intro w hwo
    obtain ⟨hwl,hws,hcw⟩ := (large_set_correspondence n o D c gs rows w hw ho hc hr).mp hwo
    exact canonical_unique w z D rows.length hwl hl hws hs ((hu _ hcw).trans he.symm))
  refine ⟨c,hcp,hc,T,hT,?_⟩
  rw [← he]
  exact extract_complete D rows.length c _ z hmem hl hs (fun y hy => (hT.2 y (he ▸ hy)).1)

-- Collect all cutoffs, retaining even syntactically valid false records.
def recordsFor (E : Enumerator) (n o D : Nat) (gs : List Gate) (rows : List Row) : List (Finset Nat) :=
  (List.range (2^rows.length)).flatMap (fun i => extractRecords D rows.length (i+1)
    (E (largeQuery n o D (i+1) gs rows) (D*rows.length)))

theorem records_valid (E : Enumerator) (n o D : Nat) (gs : List Gate) (rows : List Row) (T : Finset Nat)
    (ht : T ∈ recordsFor E n o D gs rows) : T.card=D ∧ ∀ y ∈ T, y < 2^rows.length := by
  obtain ⟨i,hi,ht'⟩ := List.mem_flatMap.mp ht
  obtain ⟨hc,hr⟩ := extract_valid _ _ _ _ T ht'
  exact ⟨hc,fun y hy => lt_of_lt_of_le (hr y hy) (by have := List.mem_range.mp hi; omega)⟩

theorem records_true (E : Enumerator) (hE : SingletonCoverage E) (n o D : Nat) (gs : List Gate) (rows : List Row)
    (hw : wellFormed n gs) (ho : o < n+gs.length) (hr : ∀ row ∈ rows, ∀ j ∈ row.wires, j < n)
    (hD : 0 < D) (hocc : D ≤ (occupied (acceptedSet n o gs) (projValue n rows)).card) :
    ∃ T ∈ recordsFor E n o D gs rows, ∀ y ∈ T, ∃ x ∈ acceptedSet n o gs, projValue n rows x=y := by
  obtain ⟨c,hcp,hc,T,ht,hm⟩ := critical_query_record E hE n o D gs rows hw ho hr hD hocc
  refine ⟨T,?_,fun y hy => (ht.2 y hy).2⟩
  apply List.mem_flatMap.mpr
  refine ⟨c-1,List.mem_range.mpr (by omega),?_⟩
  simpa only [show c-1+1=c by omega] using hm

open scoped BigOperators

def incidence (K : Nat) (rs : List (Finset Nat)) (i : Fin rs.length) (j : Fin K) : Bool := decide (j.val ∈ rs[i.val])

theorem incidence_row (K D : Nat) (rs : List (Finset Nat))
    (h : ∀ T ∈ rs, T.card=D ∧ ∀ y ∈ T, y < K) (i : Fin rs.length) :
    (∑ j : Fin K, if incidence K rs i j=true then 1 else 0)=D := by
  classical
  let T := rs[i.val]
  have ht : T ∈ rs := List.getElem_mem i.isLt
  let F : Finset (Fin K) := Finset.univ.filter (fun j => j.val ∈ T)
  let emb : Fin K ↪ Nat := ⟨Fin.val,Fin.val_injective⟩
  have he : F.map emb=T := by
    ext y
    constructor
    · intro hy
      obtain ⟨j,hj,hjy⟩ := Finset.mem_map.mp hy
      have hj' := (Finset.mem_filter.mp hj).2
      change j.val=y at hjy
      rwa [← hjy]
    · intro hy
      exact Finset.mem_map.mpr ⟨⟨y,(h T ht).2 y hy⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩,rfl⟩
  have hc : F.card=D := by rw [← Finset.card_map emb,he]; exact (h T ht).1
  simp only [incidence,decide_eq_true_eq]
  rw [Finset.sum_ite]
  simpa [F] using hc

def selectRecords (K D : Nat) (rs : List (Finset Nat)) : Finset Nat :=
  if hK : 0 < K then
    (chosen (incidence K rs) ⟨0,hK⟩ Finset.univ (roundBudget K D rs.length)).map ⟨Fin.val,Fin.val_injective⟩
  else ∅

theorem selected_record_contract (K D : Nat) (rs : List (Finset Nat)) (hK : 0 < K) (hD : 0 < D) (hd : D ≤ K)
    (h : ∀ T ∈ rs, T.card=D ∧ ∀ y ∈ T, y < K) :
    (selectRecords K D rs).card ≤ roundBudget K D rs.length ∧ (selectRecords K D rs).card ≤ K ∧
      (∀ y ∈ selectRecords K D rs, y < K) ∧ ∀ T ∈ rs, ∃ y ∈ selectRecords K D rs, y∈T := by
  classical
  let a := incidence K rs
  let d : Fin K := ⟨0,hK⟩
  let X := chosen a d Finset.univ (roundBudget K D rs.length)
  have hg := greedy_budget a d Finset.univ hD hd (incidence_row K D rs h)
  simp only [Finset.card_univ,Fintype.card_fin] at hg
  have he : selectRecords K D rs=X.map ⟨Fin.val,Fin.val_injective⟩ := by simp [selectRecords,hK,X,a,d]
  rw [he,Finset.card_map]
  refine ⟨hg.1,hg.2.1,?_,?_⟩
  · intro y hy
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hy
    exact j.isLt
  · intro T hT
    obtain ⟨i,hi,hv⟩ := List.mem_iff_getElem.mp hT
    let j : Fin rs.length := ⟨i,hi⟩
    obtain ⟨k,hk,ha⟩ := hg.2.2 j (Finset.mem_univ _)
    refine ⟨k.val,Finset.mem_map.mpr ⟨k,hk,rfl⟩,?_⟩
    have hm : k.val ∈ rs[i] := by simpa [a,incidence,j] using ha
    simpa [hv] using hm

def selectedFor (E : Enumerator) (n o D : Nat) (gs : List Gate) (rows : List Row) : Finset Nat :=
  selectRecords (2^rows.length) D (recordsFor E n o D gs rows)

-- Keep projection tags. Enumeration scans the finite universe, never an unknown witness set.
abbrev Pair := List Row × Nat
def pairsFor (E : Enumerator) (n o D : Nat) (gs : List Gate) (rows : List Row) : List Pair :=
  let selected := selectedFor E n o D gs rows
  ((List.range (2^rows.length)).filter (fun y => decide (y ∈ selected))).map (fun y => (rows,y))
def selectedPairs (E : Enumerator) (n o D : Nat) (gs : List Gate) (family : List (List Row)) : List Pair :=
  family.flatMap (pairsFor E n o D gs)

theorem critical_to_hit (E : Enumerator) (hE : SingletonCoverage E) (n o D : Nat) (gs : List Gate) (rows : List Row)
    (hw : wellFormed n gs) (ho : o < n+gs.length) (hr : ∀ row ∈ rows, ∀ j ∈ row.wires, j < n)
    (hD : 0 < D) (hd : D ≤ 2^rows.length)
    (hocc : D ≤ (occupied (acceptedSet n o gs) (projValue n rows)).card) :
    ∃ x ∈ acceptedSet n o gs, (rows,projValue n rows x) ∈ pairsFor E n o D gs rows := by
  obtain ⟨T,hT,htrue⟩ := records_true E hE n o D gs rows hw ho hr hD hocc
  have hg := selected_record_contract (2^rows.length) D (recordsFor E n o D gs rows) (by positivity) hD hd (records_valid E n o D gs rows)
  obtain ⟨y,hy,hyT⟩ := hg.2.2.2 T hT
  obtain ⟨x,hx,he⟩ := htrue y hyT
  refine ⟨x,hx,?_⟩
  rw [he]
  apply List.mem_map.mpr
  exact ⟨y,List.mem_filter.mpr ⟨List.mem_range.mpr (hg.2.2.1 y hy),by exact decide_eq_true_eq.mpr hy⟩,rfl⟩

theorem pairs_count (E : Enumerator) (n o D p : Nat) (gs : List Gate) (family : List (List Row))
    (h : ∀ rows ∈ family, rows.length=p) : (selectedPairs E n o D gs family).length ≤ family.length*2^p := by
  induction family with
  | nil => simp [selectedPairs]
  | cons rows tail ih =>
    have hp := h rows (by simp)
    have ht := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
    have hb : (pairsFor E n o D gs rows).length ≤ 2^p := by
      unfold pairsFor
      dsimp only
      rw [List.length_map]
      calc
        _ ≤ (List.range (2^rows.length)).length := List.length_filter_le _ _
        _ = 2^p := by simp [hp]
    simp only [selectedPairs,List.flatMap_cons,List.length_append,List.length_cons] at *
    rw [Nat.succ_mul]
    omega

-- Scan actual bit strings, not numeric labels or purported truth certificates.
def acceptB (n o : Nat) (gs : List Gate) (w : List Bool) : Bool := decide (w.length=n) && readWire (run w gs) o

theorem acceptB_spec (n o : Nat) (gs : List Gate) (w : List Bool) : acceptB n o gs w=true ↔ Accept n o gs w := by simp [acceptB,Bool.and_eq_true]

def replyWords (b n : Nat) (z : List Bool) : List (List Bool) :=
  if z.length=b*n then (List.range b).map (fun i => bitsAt (readWire z) (i*n) n) else []
def smallCandidates (E : Enumerator) (n o B : Nat) (gs : List Gate) : List (List Bool) :=
  (List.range B).flatMap (fun i => (E (smallQuery n o (i+1) gs) ((i+1)*n)).flatMap (replyWords (i+1) n))
def smallScan (E : Enumerator) (n o B : Nat) (gs : List Gate) := firstAccepted (acceptB n o gs) (smallCandidates E n o B gs)

theorem small_scan_sound (E : Enumerator) (n o B : Nat) (gs : List Gate) (w : List Bool)
    (h : smallScan E n o B gs=some w) : Accept n o gs w :=
  (acceptB_spec n o gs w).mp (firstAccepted_sound _ _ w h).2

theorem small_scan_failure (E : Enumerator) (hE : SingletonCoverage E) (n o B : Nat) (gs : List Gate)
    (hw : wellFormed n gs) (ho : o < n+gs.length) (h : smallScan E n o B gs=none) :
    (acceptedSet n o gs).card=0 ∨ B < (acceptedSet n o gs).card := by
  let b := (acceptedSet n o gs).card
  by_cases hb : b=0
  · exact Or.inl hb
  · right
    by_contra hn
    have hB : b ≤ B := by omega
    have hp : 0 < b := by omega
    obtain ⟨z,hz,hout,he⟩ := small_singleton E hE n o b gs hw ho rfl
    obtain ⟨hl,hs,ha⟩ := (small_correspondence n o b gs z hw ho).mp hout
    let w := bitsAt (readWire z) 0 n
    have hac := ha 0 hp
    have hm : w ∈ smallCandidates E n o B gs := by
      apply List.mem_flatMap.mpr
      refine ⟨b-1,List.mem_range.mpr (by omega),?_⟩
      rw [show b-1+1=b by omega]
      apply List.mem_flatMap.mpr
      refine ⟨z,hz,?_⟩
      simp only [replyWords,if_pos hl,List.mem_map]
      exact ⟨0,List.mem_range.mpr hp,by simp [w]⟩
    have hf := (firstAccepted_none _ _).mp h w hm
    exact hf ((acceptB_spec n o gs w).mpr (by simpa [w] using hac))

-- Conditional on the constructive projection theorem, the large branch has
-- an actual tagged accepting fiber after the verified small scan fails.
theorem large_branch_hit (E : Enumerator) (hE : SingletonCoverage E) (n o B D p : Nat) (gs : List Gate)
    (family : List (List Row)) (hw : wellFormed n gs) (ho : o < n+gs.length)
    (hwidth : ∀ rows ∈ family, rows.length=p)
    (hr : ∀ rows ∈ family, ∀ row ∈ rows, ∀ j ∈ row.wires, j < n)
    (hD : 0 < D) (hd : D ≤ 2^p)
    (hbalanced : B < (acceptedSet n o gs).card → ∃ rows ∈ family, D ≤ (occupied (acceptedSet n o gs) (projValue n rows)).card)
    (hsmall : smallScan E n o B gs=none) (hsat : (acceptedSet n o gs).Nonempty) :
    ∃ x ∈ acceptedSet n o gs, ∃ rows, (rows,projValue n rows x) ∈ selectedPairs E n o D gs family := by
  have hf := small_scan_failure E hE n o B gs hw ho hsmall
  have hp := Finset.card_pos.mpr hsat
  have hb : B < (acceptedSet n o gs).card := by omega
  obtain ⟨rows,hm,hocc⟩ := hbalanced hb
  obtain ⟨x,hx,hh⟩ := critical_to_hit E hE n o D gs rows hw ho (hr rows hm) hD (by rw [hwidth rows hm]; exact hd) hocc
  exact ⟨x,hx,rows,List.mem_flatMap.mpr ⟨rows,hm,hh⟩⟩

-- A verifier is always well formed. The proof fields are erased by execution.
structure Verifier where
  n : Nat
  o : Nat
  gs : List Gate
  hw : wellFormed n gs
  ho : o < n+gs.length

def VSat (s : Verifier) : Prop := ∃ w, Accept s.n s.o s.gs w

def brute (s : Verifier) : Bool :=
  (firstAccepted (acceptB s.n s.o s.gs) ((List.range (2^s.n)).map (word s.n))).isSome

theorem brute_correct (s : Verifier) : brute s=true ↔ VSat s := by
  unfold brute
  generalize he : firstAccepted (acceptB s.n s.o s.gs) ((List.range (2^s.n)).map (word s.n)) = r
  cases r with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    rintro ⟨w,hw⟩
    have h := word_inverse w
    rw [hw.1] at h
    have hr := msb_range w
    rw [hw.1] at hr
    have hm : w ∈ (List.range (2^s.n)).map (word s.n) := List.mem_map.mpr ⟨msbValue w,List.mem_range.mpr hr,h⟩
    exact ((firstAccepted_none _ _).mp he w hm) ((acceptB_spec _ _ _ _).mpr hw)
  | some w =>
    simp only [Option.isSome_some, true_iff]
    exact ⟨w,(acceptB_spec _ _ _ _).mp (firstAccepted_sound _ _ w he).2⟩

theorem accepted_nonempty (s : Verifier) : (acceptedSet s.n s.o s.gs).Nonempty ↔ VSat s := by
  constructor
  · rintro ⟨x,hx⟩
    have hr := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
    refine ⟨word s.n x,(accepted_mem _ _ _ _ (word_length _ _)).mp ?_⟩
    rwa [word_value _ _ hr]
  · rintro ⟨w,hw⟩
    exact ⟨msbValue w,(accepted_mem _ _ _ _ hw.1).mpr hw⟩

-- The following are the exact external mathematical construction obligations.
-- No premise says that a transition preserves satisfiability or terminates.
structure ProjectionData (p B D : Nat) where
  family : Nat → List (List Row)
  width : ∀ n rows, rows ∈ family n → rows.length=p
  bounded : ∀ n rows, rows ∈ family n → ∀ row ∈ rows, ∀ j ∈ row.wires, j < n
  balanced : ∀ s : Verifier, p < s.n → B < (acceptedSet s.n s.o s.gs).card →
    ∃ rows ∈ family s.n, D ≤ (occupied (acceptedSet s.n s.o s.gs) (projValue s.n rows)).card

-- Inverse rows are supplied by the unformalized constructive matrix inverse.
-- The contract is purely a fiber statement for ALL old words, not just SAT
-- witnesses. It requires a matching actual table code and the decoded bits.
structure InverseData (p : Nat) (family : Nat → List (List Row)) where
  rows : Nat → List Pair → List (List Row)
  count : ∀ n ps, (rows n ps).length=ps.length
  bounded : ∀ n ps, p < n → ∀ a ∈ buildTable (p-1) 0 (rows n ps),
    ∀ j < n, ∀ t ∈ (getRow a j).wires, t < n-1
  support : ∀ n ps, p < n → ∀ a ∈ buildTable (p-1) 0 (rows n ps),
    ∀ j < n, (getRow a j).wires.length ≤ n
  liftFiber : ∀ n ps, 0 < p → p < n → ps.length ≤ 2^(p-1) →
    (∀ pair ∈ ps, pair.1 ∈ family n) →
    ∀ w : List Bool, w.length=n → ∀ rs, (rs,projValue n rs (msbValue w)) ∈ ps →
      ∃ u : List Bool, u.length=n-1 ∧ ∃ a ∈ buildTable (p-1) 0 (rows n ps),
        codeMatches (readWire u) 0 a.code=true ∧
        (List.range n).map (fun j => rowValue (readWire u) (getRow a j))=w

def inverseTable {family : Nat → List (List Row)} (p : Nat) (I : InverseData p family) (n : Nat) (ps : List Pair) : List Entry := buildTable (p-1) 0 (I.rows n ps)

theorem inverse_expr_bound {family : Nat → List (List Row)} (p : Nat) (I : InverseData p family) (n : Nat) (ps : List Pair) (hn : p < n) :
    ∀ e ∈ validExpr (inverseTable p I n ps) :: tableExprs n (inverseTable p I n ps), bounded (n-1) e := by
  apply table_exprs_bounded
  · intro a ha
    obtain ⟨i,hi,hcode,hrow⟩ := buildTable_member _ _ _ a ha
    rw [hcode,index_width]
    omega
  · intro j hj a ha
    exact I.bounded n ps hn a ha j hj

def shorten {family : Nat → List (List Row)} (p : Nat) (I : InverseData p family) (s : Verifier) (ps : List Pair) (hn : p < s.n) : Verifier :=
  let xs := inverseTable p I s.n ps
  let G := guardedGates (s.n-1) (validExpr xs) (tableExprs s.n xs) s.gs s.o
  { n := s.n-1, o := s.n-1+G.length-1, gs := G,
    hw := guarded_valid _ _ _ _ _ (inverse_expr_bound p I s.n ps hn)
      (by simpa [tableExprs] using s.hw) (by simpa [tableExprs] using s.ho),
    ho := by
      have h : G.length = (decoder (s.n-1) (validExpr xs) (tableExprs s.n xs)).length+s.gs.length+1 :=
        guarded_length (s.n-1) (validExpr xs) (tableExprs s.n xs) s.gs s.o
      change s.n-1+G.length-1 < s.n-1+G.length
      omega }

theorem shorten_eval {family : Nat → List (List Row)} (p : Nat) (I : InverseData p family) (s : Verifier) (ps : List Pair) (hn : p < s.n) (u : List Bool)
    (hu : u.length=s.n-1) :
    readWire (run u (shorten p I s ps hn).gs) (shorten p I s ps hn).o =
      (eval (readWire u) (validExpr (inverseTable p I s.n ps)) &&
        readWire (run ((tableExprs s.n (inverseTable p I s.n ps)).map (eval (readWire u))) s.gs) s.o) := by
  have h := guarded_eval u (validExpr (inverseTable p I s.n ps)) (tableExprs s.n (inverseTable p I s.n ps)) s.gs s.o
    (by rw [hu]; exact inverse_expr_bound p I s.n ps hn)
    (by simpa [tableExprs] using s.hw) (by simpa [tableExprs] using s.ho)
  rw [hu] at h
  exact h

theorem shorten_sound {family : Nat → List (List Row)} (p : Nat) (I : InverseData p family) (s : Verifier) (ps : List Pair) (hn : p < s.n) :
    VSat (shorten p I s ps hn) → VSat s := by
  rintro ⟨u,hu,ha⟩
  rw [shorten_eval p I s ps hn u hu] at ha
  let xs := inverseTable p I s.n ps
  let w := (tableExprs s.n xs).map (eval (readWire u))
  have h : readWire (run w s.gs) s.o = true := by
    change (eval (readWire u) (validExpr xs) && readWire (run w s.gs) s.o) = true at ha
    cases hv : eval (readWire u) (validExpr xs) <;> simp [hv] at ha
    exact ha
  exact ⟨w,by simp [w,tableExprs],h⟩

theorem shorten_complete {family : Nat → List (List Row)} (p : Nat) (I : InverseData p family) (s : Verifier) (ps : List Pair) (hn : p < s.n) (hp : 0 < p)
    (hc : ps.length ≤ 2^(p-1)) (hf : ∀ pair ∈ ps, pair.1 ∈ family s.n)
    (w : List Bool) (hw : Accept s.n s.o s.gs w)
    (rs : List Row) (hm : (rs,projValue s.n rs (msbValue w)) ∈ ps) : VSat (shorten p I s ps hn) := by
  obtain ⟨u,hu,a,ha,hmatch,hdecode⟩ := I.liftFiber s.n ps hp hn hc hf w hw.1 rs hm
  let xs := inverseTable p I s.n ps
  have hunique : ∀ z ∈ xs, codeMatches (readWire u) 0 z.code=true → z=a := by
    intro z hz hzm
    exact buildTable_unique (p-1) 0 (I.rows s.n ps) (readWire u) (by rw [I.count]; omega) z a hz ha hzm hmatch
  have he : (tableExprs s.n xs).map (eval (readWire u))=w := by
    rw [← hdecode]
    simp only [tableExprs,List.map_map]
    apply List.map_congr_left
    intro j hj
    exact output_unique _ _ _ _ ha hmatch hunique
  have hv : eval (readWire u) (validExpr xs)=true := (valid_eval _ _).mpr ⟨a,ha,hmatch⟩
  refine ⟨u,hu,?_⟩
  rw [shorten_eval p I s ps hn u hu]
  change (eval (readWire u) (validExpr xs) && readWire (run ((tableExprs s.n xs).map (eval (readWire u))) s.gs) s.o)=true
  rw [hv,he,hw.2] <;> rfl

-- This executable step performs the actual enumerator calls, scans, greedy
-- selection and guarded one-copy shortening. The only exceptional fallback
-- is exhaustive search. No test of singletonhood or occupancy is executed.
def censusStep (E : Enumerator) (p B D : Nat) (P : ProjectionData p B D) (I : InverseData p P.family) (s : Verifier) : Sum Bool Verifier :=
  if hn : p < s.n then
    match smallScan E s.n s.o B s.gs with
    | some _ => .inl true
    | none =>
      let ps := selectedPairs E s.n s.o D s.gs (P.family s.n)
      if ps.length=0 then .inl false
      else if ps.length ≤ 2^(p-1) then .inr (shorten p I s ps hn)
      else .inl (brute s)
  else .inl (brute s)

theorem step_hit (E : Enumerator) (hE : SingletonCoverage E) (p B D : Nat) (P : ProjectionData p B D) (s : Verifier)
    (hn : p < s.n) (hD : 0 < D) (hd : D ≤ 2^p) (hsmall : smallScan E s.n s.o B s.gs=none) (hs : VSat s) :
    ∃ w, Accept s.n s.o s.gs w ∧ ∃ rs, (rs,projValue s.n rs (msbValue w)) ∈ selectedPairs E s.n s.o D s.gs (P.family s.n) := by
  obtain ⟨x,hx,rs,hm⟩ := large_branch_hit E hE s.n s.o B D p s.gs (P.family s.n) s.hw s.ho
    (P.width s.n) (P.bounded s.n) hD hd (P.balanced s hn) hsmall ((accepted_nonempty s).mpr hs)
  have hr := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
  let w := word s.n x
  have hv : msbValue w=x := word_value _ _ hr
  have ha : Accept s.n s.o s.gs w := (accepted_mem _ _ _ _ (word_length _ _)).mp (hv.symm ▸ hx)
  exact ⟨w,ha,rs,hv.symm ▸ hm⟩

theorem step_terminal (E : Enumerator) (hE : SingletonCoverage E) (p B D : Nat) (P : ProjectionData p B D) (I : InverseData p P.family)
    (hD : 0 < D) (hd : D ≤ 2^p) (s : Verifier) (a : Bool) (h : censusStep E p B D P I s=.inl a) : a=true ↔ VSat s := by
  by_cases hn : p < s.n
  · cases hs : smallScan E s.n s.o B s.gs with
    | some w =>
      have he : true=a := by simpa [censusStep,hn,hs] using h
      subst a
      exact ⟨fun _ => ⟨w,small_scan_sound _ _ _ _ _ _ hs⟩,fun _ => rfl⟩
    | none =>
      let ps := selectedPairs E s.n s.o D s.gs (P.family s.n)
      by_cases hz : ps.length=0
      · have he : false=a := by simpa [censusStep,hn,hs,← show ps=selectedPairs E s.n s.o D s.gs (P.family s.n) from rfl,hz] using h
        subst a
        constructor
        · intro hf; contradiction
        · intro ha
          obtain ⟨w,hw,rs,hm⟩ := step_hit E hE p B D P s hn hD hd hs ha
          have hpos : 0 < ps.length := List.length_pos_of_mem hm
          omega
      · by_cases hc : ps.length ≤ 2^(p-1)
        · simp [censusStep,hn,hs,← show ps=selectedPairs E s.n s.o D s.gs (P.family s.n) from rfl,hz,hc] at h
        · have he : brute s=a := by simpa [censusStep,hn,hs,← show ps=selectedPairs E s.n s.o D s.gs (P.family s.n) from rfl,hz,hc] using h
          rw [← he]; exact brute_correct s
  · have he : brute s=a := by simpa [censusStep,hn] using h
    rw [← he]; exact brute_correct s

theorem step_continue (E : Enumerator) (hE : SingletonCoverage E) (p B D : Nat) (P : ProjectionData p B D) (I : InverseData p P.family)
    (hp : 0 < p) (hD : 0 < D) (hd : D ≤ 2^p) (s t : Verifier) (h : censusStep E p B D P I s=.inr t) :
    (VSat t ↔ VSat s) ∧ t.n < s.n := by
  by_cases hn : p < s.n
  · cases hs : smallScan E s.n s.o B s.gs with
    | some w => simp [censusStep,hn,hs] at h
    | none =>
      let ps := selectedPairs E s.n s.o D s.gs (P.family s.n)
      by_cases hz : ps.length=0
      · simp [censusStep,hn,hs,← show ps=selectedPairs E s.n s.o D s.gs (P.family s.n) from rfl,hz] at h
      · by_cases hc : ps.length ≤ 2^(p-1)
        · have he : shorten p I s ps hn=t := by simpa [censusStep,hn,hs,← show ps=selectedPairs E s.n s.o D s.gs (P.family s.n) from rfl,hz,hc] using h
          subst t
          refine ⟨⟨shorten_sound p I s ps hn,?_⟩,?_⟩
          · intro hsat
            obtain ⟨w,hw,rs,hm⟩ := step_hit E hE p B D P s hn hD hd hs hsat
            have hf : ∀ pair ∈ ps, pair.1 ∈ P.family s.n := by
              intro pair hpair
              change pair ∈ (P.family s.n).flatMap (pairsFor E s.n s.o D s.gs) at hpair
              obtain ⟨rows,hrows,hm'⟩ := List.mem_flatMap.mp hpair
              unfold pairsFor at hm'
              obtain ⟨y,hy,he'⟩ := List.mem_map.mp hm'
              rw [← he']
              exact hrows
            exact shorten_complete p I s ps hn hp hc hf w hw rs hm
          · change s.n-1 < s.n; omega
        · simp [censusStep,hn,hs,← show ps=selectedPairs E s.n s.o D s.gs (P.family s.n) from rfl,hz,hc] at h
  · simp [censusStep,hn] at h

-- The formerly assumed transition contracts of FV8-E now follow from the
-- concrete step, conditional only on the stated construction interfaces.
theorem conditional_decider (E : Enumerator) (hE : SingletonCoverage E) (p B D : Nat) (P : ProjectionData p B D) (I : InverseData p P.family)
    (hp : 0 < p) (hD : 0 < D) (hd : D ≤ 2^p) (s : Verifier) :
    ∃ a, reduceLoop (censusStep E p B D P I) (s.n+1) s=some a ∧ (a=true ↔ VSat s) := by
  exact reduceLoop_decides (censusStep E p B D P I) Verifier.n VSat
    (step_terminal E hE p B D P I hD hd) (step_continue E hE p B D P I hp hD hd) s

-- Global accounting of actual query and installed verifier sizes. The
-- selected table, not the reply list or the census query, enters the verifier.
theorem valid_size_bound (b : Nat) (xs : List Entry) (h : ∀ a ∈ xs, a.code.length ≤ b) :
    size (validExpr xs) ≤ 1+xs.length*(4*b+2) := by
  induction xs with
  | nil => simp [validExpr,size]
  | cons a tail ih =>
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [validExpr,orE,size,guard_size,List.length_cons]
    rw [Nat.succ_mul tail.length (4*b+2)]
    omega

theorem expression_sum_bound (es : List Expr) (M : Nat) (h : ∀ e ∈ es, size e ≤ M) :
    (es.map size).sum ≤ es.length*M := by
  induction es with
  | nil => simp
  | cons e tail ih =>
    have he := h e (by simp)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

def layerCost (m C : Nat) : Nat := (m+1)*(1+C*(6*m+6))+1

theorem shorten_gate_bound {family : Nat → List (List Row)} (p : Nat) (I : InverseData p family) (s : Verifier) (ps : List Pair) (hn : p < s.n)
    (m C : Nat) (hm : s.n ≤ m) (hC : ps.length ≤ C) :
    (shorten p I s ps hn).gs.length ≤ s.gs.length+layerCost m C := by
  let xs := inverseTable p I s.n ps
  have hlen : xs.length=ps.length := by simp [xs,inverseTable,buildTable_length,I.count]
  have hcode : ∀ a ∈ xs, a.code.length ≤ m := by
    intro a ha
    obtain ⟨i,hi,hc,hr⟩ := buildTable_member _ _ _ a ha
    rw [hc,index_width]
    omega
  let M := 1+C*(6*m+6)
  let es := validExpr xs :: tableExprs s.n xs
  have hsize : ∀ e ∈ es, size e ≤ M := by
    intro e he
    change e ∈ validExpr xs :: tableExprs s.n xs at he
    rcases List.mem_cons.mp he with he | he
    · subst e
      have hv := valid_size_bound m xs hcode
      apply le_trans hv
      dsimp [M]
      rw [hlen]
      exact Nat.add_le_add_left (Nat.mul_le_mul hC (by omega)) 1
    · change e ∈ (List.range s.n).map (fun j => outputExpr j xs) at he
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
      have hv := output_size j m m xs (fun a ha => ⟨hcode a ha,le_trans (I.support s.n ps hn a ha j (List.mem_range.mp hj)) hm⟩)
      apply le_trans hv
      dsimp [M]
      rw [hlen]
      exact Nat.add_le_add_left (Nat.mul_le_mul hC (by omega)) 1
  have ht := expression_sum_bound es M hsize
  have hle : es.length=s.n+1 := by simp [es,tableExprs,Nat.add_comm]
  rw [hle] at ht
  have hm' : (s.n+1)*M ≤ (m+1)*M := Nat.mul_le_mul_right M (by omega)
  have hg := guarded_length (s.n-1) (validExpr xs) (tableExprs s.n xs) s.gs s.o
  change (shorten p I s ps hn).gs.length = _ at hg
  rw [hg]
  change (batch (s.n-1) es).length+s.gs.length+1 ≤ s.gs.length+layerCost m C
  rw [batch_length]
  unfold layerCost
  dsimp [M] at ht hm'
  omega

def qCap (m : Nat) : Nat := 64*(m+2)^2
def kCap (m : Nat) : Nat := (qCap m)^4
def bCap (m : Nat) : Nat := 16*(m+2)^4
def gCap (m : Nat) : Nat := m+m*layerCost m (qCap m*kCap m)
def guardCap (m : Nat) : Nat := 1+bCap m*(10+18*m+m*(2*m+24))
def globalEnvelope (m : Nat) : Nat := queryEnvelope (bCap m*m) (bCap m) m (gCap m) (guardCap m)
-- Prefix width serialized in unary as a separate interface parameter.
def interfaceEnvelope (m : Nat) : Nat := globalEnvelope m+bCap m*m+1
def callCap (m : Nat) : Nat := (m+1)*(bCap m+qCap m*kCap m)

theorem global_gate_bound (m : Nat) (g : Nat → Nat) (h0 : g 0 ≤ m)
    (hs : ∀ t, g (t+1) ≤ g t+layerCost m (qCap m*kCap m)) (t : Nat) (ht : t ≤ m) : g t ≤ gCap m := by
  have h := layer_growth g (layerCost m (qCap m*kCap m)) hs t
  unfold gCap
  have ht' := Nat.mul_le_mul_right (layerCost m (qCap m*kCap m)) ht
  omega

theorem global_query_envelope (m p b n g S : Nat) (hp : p ≤ bCap m*m) (hb : b ≤ bCap m) (hn : n ≤ m)
    (hg : g ≤ gCap m) (hs : S ≤ guardCap m) : queryEnvelope p b n g S ≤ globalEnvelope m := by
  unfold globalEnvelope queryEnvelope
  dsimp only
  have hN : p+b*(n+g)+S ≤ bCap m*m+bCap m*(m+gCap m)+guardCap m :=
    Nat.add_le_add (Nat.add_le_add hp (Nat.mul_le_mul hb (Nat.add_le_add hn hg))) hs
  have hM : b*(4*g+1)+4*S+1 ≤ bCap m*(4*gCap m+1)+4*guardCap m+1 :=
    Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul hb (by omega)) (Nat.mul_le_mul_left 4 hs)) 1
  have hprod := Nat.mul_le_mul hM (show 5+3*(p+b*(n+g)+S+2) ≤ 5+3*(bCap m*m+bCap m*(m+gCap m)+guardCap m+2) by omega)
  omega

theorem global_small_query_bound (m b : Nat) (s : Verifier) (hn : s.n ≤ m) (hg : s.gs.length ≤ gCap m) (hb : b ≤ bCap m) :
    let e := smallGuard b s.n (s.n+s.gs.length)
    (encodeCNF (b*s.n+b*(s.n+s.gs.length)+size e) (smallQuery s.n s.o b s.gs)).length ≤ globalEnvelope m := by
  dsimp only
  apply le_trans (small_query_bound b s.n s.o s.gs s.hw s.ho)
  apply global_query_envelope m _ _ _ _ _ (Nat.mul_le_mul hb hn) hb hn hg
  unfold guardCap
  exact Nat.add_le_add_left (Nat.mul_le_mul hb (by omega)) 1

theorem global_large_query_bound (m b c : Nat) (s : Verifier) (rows : List Row) (hn : s.n ≤ m) (hg : s.gs.length ≤ gCap m)
    (hb : b ≤ bCap m) (hp : rows.length ≤ m) (hc : c ≤ 2^rows.length)
    (hr : ∀ row ∈ rows, ∀ j ∈ row.wires, j < s.n) (hs : ∀ row ∈ rows, row.wires.length ≤ s.n) :
    let e := largeGuard b (s.n+s.gs.length) c rows
    (encodeCNF (b*rows.length+b*(s.n+s.gs.length)+size e) (largeQuery s.n s.o b c s.gs rows)).length ≤ globalEnvelope m := by
  dsimp only
  apply le_trans (large_query_bound b s.n s.o c s.gs rows s.hw s.ho hc hr hs)
  apply global_query_envelope m _ _ _ _ _ (Nat.mul_le_mul hb hp) hb hn hg
  unfold guardCap
  have hprod : rows.length*(2*s.n+24) ≤ m*(2*m+24) := Nat.mul_le_mul hp (by omega)
  exact Nat.add_le_add_left (Nat.mul_le_mul hb (by omega)) 1

-- Per-seed greedy budget, with an actual count independent of the number of
-- spurious records. The outer sum MUST include all q projection tags.
theorem pairs_for_budget (E : Enumerator) (n o D : Nat) (gs : List Gate) (rows : List Row)
    (hD : 0 < D) (hd : D ≤ 2^rows.length) : (pairsFor E n o D gs rows).length ≤ roundBudget (2^rows.length) D (recordsFor E n o D gs rows).length := by
  let K := 2^rows.length
  let rs := recordsFor E n o D gs rows
  let S := selectedFor E n o D gs rows
  have hg := selected_record_contract K D rs (by dsimp [K]; positivity) hD hd (records_valid E n o D gs rows)
  let ys := (List.range K).filter (fun y => decide (y∈S))
  have he : ys.toFinset=S := by
    ext y
    simp only [ys,List.mem_toFinset,List.mem_filter,List.mem_range,decide_eq_true_eq]
    exact ⟨fun h => h.2,fun h => ⟨hg.2.2.1 y h,h⟩⟩
  have hn : ys.Nodup := (List.nodup_range).filter _
  have hlen : ys.length=S.card := by rw [← he,List.toFinset_card_of_nodup hn]
  unfold pairsFor
  dsimp only
  rw [List.length_map]
  change ys.length ≤ _
  rw [hlen]
  exact hg.1

theorem total_pair_budget (E : Enumerator) (n o D p H : Nat) (gs : List Gate) (family : List (List Row))
    (hD : 0 < D) (hd : D ≤ 2^p) (hp : ∀ rows ∈ family, rows.length=p)
    (hR : ∀ rows ∈ family, roundBudget (2^p) D (recordsFor E n o D gs rows).length ≤ H) :
    (selectedPairs E n o D gs family).length ≤ family.length*H := by
  induction family with
  | nil => simp [selectedPairs]
  | cons rows tail ih =>
    have hr := hp rows (by simp)
    have h1 := pairs_for_budget E n o D gs rows hD (by rw [hr]; exact hd)
    rw [hr] at h1
    have h2 := hR rows (by simp)
    have h3 := ih (fun r hm => hp r (List.mem_cons_of_mem _ hm)) (fun r hm => hR r (List.mem_cons_of_mem _ hm))
    simp only [selectedPairs,List.flatMap_cons,List.length_append,List.length_cons] at *
    rw [Nat.succ_mul]
    omega

-- Abstract arithmetic certificate for avoiding the exhaustive fallback.
-- h is a bound on log2(record count)+1 for every projection.
theorem half_cap (q K D h : Nat) (hD : 0 < D) (hd : D ≤ K) (hh : 4*q*h ≤ D) :
    q*((K/D+1)*h) ≤ K/2 := by
  have hdiv := Nat.div_add_mod K D
  have hd' : D*(K/D+1) ≤ 2*K := by
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have ht := Nat.mul_le_mul_right (2*q*h) hd'
  have hs := Nat.mul_le_mul_right K hh
  have he : D*(2*(q*((K/D+1)*h))) ≤ D*K := by
    calc
      D*(2*(q*((K/D+1)*h))) = (D*(K/D+1))*(2*q*h) := by ring
      _ ≤ (2*K)*(2*q*h) := ht
      _ = (4*q*h)*K := by ring
      _ ≤ D*K := hs
  have hc : 2*(q*((K/D+1)*h)) ≤ K := by
    exact (Nat.le_of_mul_le_mul_left he hD)
  omega

-- With q=16*s² and D=s³, this explicit threshold implies the premise above.
theorem pc_half_cap (s K h : Nat) (hs : 0 < s) (hd : s^3 ≤ K) (hh : 64*h ≤ s) :
    (16*s^2)*((K/(s^3)+1)*h) ≤ K/2 := by
  apply half_cap _ _ _ _ (by positivity) hd
  calc
    4*(16*s^2)*h=(64*h)*s^2 := by ring
    _ ≤ s*s^2 := Nat.mul_le_mul_right _ hh
    _=s^3 := by ring

-- One-step resource invariant follows from the actual continuation branch.
theorem step_gate_growth (E : Enumerator) (p B D : Nat) (P : ProjectionData p B D) (I : InverseData p P.family)
    (s t : Verifier) (m : Nat) (hnm : s.n ≤ m) (hq : (P.family s.n).length ≤ qCap m) (hk : 2^p ≤ kCap m)
    (h : censusStep E p B D P I s=.inr t) : t.n ≤ m ∧ t.gs.length ≤ s.gs.length+layerCost m (qCap m*kCap m) := by
  by_cases hn : p < s.n
  · cases hs : smallScan E s.n s.o B s.gs with
    | some w => simp [censusStep,hn,hs] at h
    | none =>
      let ps := selectedPairs E s.n s.o D s.gs (P.family s.n)
      have hps : ps.length ≤ qCap m*kCap m := le_trans (pairs_count E s.n s.o D p s.gs (P.family s.n) (P.width s.n)) (Nat.mul_le_mul hq hk)
      by_cases hz : ps.length=0
      · simp [censusStep,hn,hs,← show ps=selectedPairs E s.n s.o D s.gs (P.family s.n) from rfl,hz] at h
      · by_cases hc : ps.length ≤ 2^(p-1)
        · have he : shorten p I s ps hn=t := by simpa [censusStep,hn,hs,← show ps=selectedPairs E s.n s.o D s.gs (P.family s.n) from rfl,hz,hc] using h
          subst t
          exact ⟨by change s.n-1 ≤ m; omega,shorten_gate_bound p I s ps hn m _ hnm hps⟩
        · simp [censusStep,hn,hs,← show ps=selectedPairs E s.n s.o D s.gs (P.family s.n) from rfl,hz,hc] at h
  · simp [censusStep,hn] at h

-- Terminal states are retained for a mathematical size recurrence only.
-- The executable reduceLoop stops at a terminal decision; traceState is not its clock.
def traceState (step : Verifier → Sum Bool Verifier) (s : Verifier) : Nat → Verifier
  | 0 => s
  | j+1 => match step (traceState step s j) with
    | .inl _ => traceState step s j
    | .inr t => t

theorem trace_resource (E : Enumerator) (p B D : Nat) (P : ProjectionData p B D) (I : InverseData p P.family)
    (s : Verifier) (m : Nat) (hn : s.n ≤ m) (hg : s.gs.length ≤ m)
    (hq : ∀ n ≤ m, (P.family n).length ≤ qCap m) (hk : 2^p ≤ kCap m) (j : Nat) (hj : j ≤ m) :
    let t := traceState (censusStep E p B D P I) s j
    t.n ≤ m ∧ t.gs.length ≤ gCap m := by
  let step := censusStep E p B D P I
  let t := traceState step s
  have hw : ∀ j, (t j).n ≤ m := by
    intro j; induction j with
    | zero => exact hn
    | succ j ih =>
      cases he : step (t j) with
      | inl a =>
        have ht : t (j+1)=t j := by change (match step (t j) with | .inl _ => t j | .inr u => u)=t j; rw [he]
        rw [ht]; exact ih
      | inr u =>
        have h' := (step_gate_growth E p B D P I (t j) u m ih (hq _ ih) hk he).1
        have ht : t (j+1)=u := by change (match step (t j) with | .inl _ => t j | .inr u => u)=u; rw [he]
        rw [ht]; exact h'
  have hstep : ∀ j, (t (j+1)).gs.length ≤ (t j).gs.length+layerCost m (qCap m*kCap m) := by
    intro j
    cases he : step (t j) with
    | inl a =>
      have ht : t (j+1)=t j := by change (match step (t j) with | .inl _ => t j | .inr u => u)=t j; rw [he]
      rw [ht]; omega
    | inr u =>
      have h' := (step_gate_growth E p B D P I (t j) u m (hw j) (hq _ (hw j)) hk he).2
      have ht : t (j+1)=u := by change (match step (t j) with | .inl _ => t j | .inr u => u)=u; rw [he]
      rw [ht]; exact h'
  exact ⟨hw j,global_gate_bound m (fun j => (t j).gs.length) hg hstep j hj⟩

-- Explicit schedule: B small calls and K calls for each projection.
def schedule (B K q : Nat) : List (Nat × Nat) :=
  ((List.range B).map (fun i => (0,i+1))) ++
  ((List.range q).flatMap (fun j => (List.range K).map (fun i => (j+1,i+1))))

theorem schedule_count (B K q : Nat) : (schedule B K q).length=B+q*K := by
  have h : ∀ ls : List Nat, (ls.flatMap (fun j => (List.range K).map (fun i => (j+1,i+1)))).length=ls.length*K := by
    intro ls
    induction ls with
    | nil => simp
    | cons a tail ih => simp [List.flatMap_cons,ih,Nat.succ_mul,Nat.add_comm]
  simp [schedule,h]

theorem global_call_bound (m B K q rounds : Nat) (hB : B ≤ bCap m) (hK : K ≤ kCap m) (hq : q ≤ qCap m) (hr : rounds ≤ m+1) :
    rounds*(schedule B K q).length ≤ callCap m := by
  rw [schedule_count]
  unfold callCap
  exact Nat.mul_le_mul hr (Nat.add_le_add hB (Nat.mul_le_mul hq hK))

end ProjectedCensusFV8G

#print axioms ProjectedCensusFV8G.bits_congr
#print axioms ProjectedCensusFV8G.bits_read
#print axioms ProjectedCensusFV8G.bits_of_list
#print axioms ProjectedCensusFV8G.row_congr
#print axioms ProjectedCensusFV8G.row_map_congr
#print axioms ProjectedCensusFV8G.query_sound
#print axioms ProjectedCensusFV8G.local_accept
#print axioms ProjectedCensusFV8G.prefix_blocks
#print axioms ProjectedCensusFV8G.shifted_bits
#print axioms ProjectedCensusFV8G.layout_prefix
#print axioms ProjectedCensusFV8G.layout_input
#print axioms ProjectedCensusFV8G.small_correspondence
#print axioms ProjectedCensusFV8G.large_correspondence
#print axioms ProjectedCensusFV8G.word_length
#print axioms ProjectedCensusFV8G.word_value
#print axioms ProjectedCensusFV8G.word_inverse
#print axioms ProjectedCensusFV8G.accepted_mem
#print axioms ProjectedCensusFV8G.tuple_length
#print axioms ProjectedCensusFV8G.projected_mem
#print axioms ProjectedCensusFV8G.projected_card
#print axioms ProjectedCensusFV8G.small_set_correspondence
#print axioms ProjectedCensusFV8G.projection_range
#print axioms ProjectedCensusFV8G.large_set_correspondence
#print axioms ProjectedCensusFV8G.tuple_list
#print axioms ProjectedCensusFV8G.sorted_lt_of_le
#print axioms ProjectedCensusFV8G.tuple_code_block
#print axioms ProjectedCensusFV8G.canonical_exists
#print axioms ProjectedCensusFV8G.canonical_unique
#print axioms ProjectedCensusFV8G.extract_valid
#print axioms ProjectedCensusFV8G.extract_complete
#print axioms ProjectedCensusFV8G.small_singleton
#print axioms ProjectedCensusFV8G.critical_query_record
#print axioms ProjectedCensusFV8G.records_valid
#print axioms ProjectedCensusFV8G.records_true
#print axioms ProjectedCensusFV8G.incidence_row
#print axioms ProjectedCensusFV8G.selected_record_contract
#print axioms ProjectedCensusFV8G.critical_to_hit
#print axioms ProjectedCensusFV8G.pairs_count
#print axioms ProjectedCensusFV8G.acceptB_spec
#print axioms ProjectedCensusFV8G.small_scan_sound
#print axioms ProjectedCensusFV8G.small_scan_failure
#print axioms ProjectedCensusFV8G.large_branch_hit
#print axioms ProjectedCensusFV8G.brute_correct
#print axioms ProjectedCensusFV8G.accepted_nonempty
#print axioms ProjectedCensusFV8G.inverse_expr_bound
#print axioms ProjectedCensusFV8G.shorten_eval
#print axioms ProjectedCensusFV8G.shorten_sound
#print axioms ProjectedCensusFV8G.shorten_complete
#print axioms ProjectedCensusFV8G.step_hit
#print axioms ProjectedCensusFV8G.step_terminal
#print axioms ProjectedCensusFV8G.step_continue
#print axioms ProjectedCensusFV8G.conditional_decider
#print axioms ProjectedCensusFV8G.valid_size_bound
#print axioms ProjectedCensusFV8G.expression_sum_bound
#print axioms ProjectedCensusFV8G.shorten_gate_bound
#print axioms ProjectedCensusFV8G.global_gate_bound
#print axioms ProjectedCensusFV8G.global_query_envelope
#print axioms ProjectedCensusFV8G.global_small_query_bound
#print axioms ProjectedCensusFV8G.global_large_query_bound
#print axioms ProjectedCensusFV8G.pairs_for_budget
#print axioms ProjectedCensusFV8G.total_pair_budget
#print axioms ProjectedCensusFV8G.half_cap
#print axioms ProjectedCensusFV8G.pc_half_cap
#print axioms ProjectedCensusFV8G.step_gate_growth
#print axioms ProjectedCensusFV8G.trace_resource
#print axioms ProjectedCensusFV8G.schedule_count
#print axioms ProjectedCensusFV8G.global_call_bound
