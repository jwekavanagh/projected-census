module
public import Research.Combinatorics.ProjectedCensusFV2Syntax
public import Research.Combinatorics.ProjectedCensusFV2Hash

/-! Section 5.2. Compile the polynomial hashes to actual parity rows
and lift a CNF comparator to a projected circuit list. -/
@[expose] public section
namespace ProjectedCensusFV2Masks
open ProjectedCensusFV8 ProjectedCensusFV8C ProjectedCensusFV8D
open ProjectedCensusFV8E ProjectedCensusFV8G ProjectedCensusFV2Comparator ProjectedCensusFV2Hash
open ProjectedCensusFV2E

def mask (c : ℕ → Bool) : ℕ → List ℕ
  | 0 => []
  | n+1 => if c n then n :: mask c n else mask c n

theorem mask_bound (c : ℕ → Bool) (n : ℕ) :
    (mask c n).length ≤ n ∧ ∀ j ∈ mask c n, j < n := by
  induction n with
  | zero => simp [mask]
  | succ n ih =>
    rw [mask]
    split <;> (try simp only [List.length_cons, List.mem_cons]) <;>
      constructor
    · omega
    · rintro j (rfl|hj)
      · omega
      · exact Nat.lt_succ_of_lt (ih.2 j hj)
    · omega
    · exact fun j hj => Nat.lt_succ_of_lt (ih.2 j hj)

variable {F Y : Type} [Field F] [AddCommGroup Y]

def row (p : F →+ Y) (i : F × F) (bit : Y → Bool) (j : ℕ) : Row :=
  ⟨false, mask (fun l => bit (p (i.2 * i.1^l))) j⟩

theorem parity_sum (b : F → Bool) (zero : b 0 = false)
    (add : ∀ u v, b (u+v) = (b u != b v)) (a : F) (w : List Bool) (j : ℕ) :
    parity (readWire w) (mask (fun l => b (a^l)) j) =
      b (∑ l ∈ Finset.range j, if readWire w l then a^l else 0) := by
  induction j with
  | zero => simp [mask, parity, zero]
  | succ j ih =>
    rw [Finset.sum_range_succ, add, mask]
    cases h : b (a^j) <;> cases t : readWire w j <;>
      simp [parity, ih, h, t, zero]

theorem computes (p : F →+ Y) (i : F × F) (bit : Y → Bool)
    (zero : bit 0 = false) (add : ∀ u v, bit (u+v) = (bit u != bit v))
    (w : List Bool) (j : ℕ) :
    rowValue (readWire w) (row p i bit j) =
      bit (hashMap p i (embedBits F j (w.take j))) := by
  let b := fun x => bit (p (i.2*x))
  have h := parity_sum b (by simp [b,zero]) (by
    intro u v
    simp [b,mul_add,add]) i.1 w j
  have sums : (∑ l : Fin j, embedBits F j (w.take j) l * i.1 ^ l.val) =
      ∑ l ∈ Finset.range j, if readWire w l then i.1^l else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro l _
    simp [embedBits,readWire,l.isLt, ite_mul]
    rfl
  simp only [rowValue,row,hashMap,sums]
  simpa [b] using h

def queries (s : Verifier) (p : F →+ Y) (bits : ℕ → Y → Bool) (k j : ℕ)
    (i : F × F) : List (List Bool) :=
  (List.range k).map fun l => encodedHashQuery s (row p i (bits l) j)




theorem query_sat (s : Verifier) (r : Row) (hr : ∀ l ∈ r.wires, l < s.n) :
    SAT (encodedHashQuery s r) ↔
      ∃ w, Accept s.n s.o s.gs w ∧ rowValue (readWire w) r = true := by
  have hb := attach_guard_bounded (s.n+s.gs.length) (circuitCNF s.n s.o s.gs) (rowExpr r)
    (circuit_cnf_bounded _ _ _ s.hw s.ho) (row_bounded _ _ (fun j hj => by have h := hr j hj; omega))
  rw [← hash_query_correct s r hr]
  unfold SAT encodedHashQuery
  rw [formula_roundtrip]
  constructor
  · rintro ⟨n,cs,h,_,_,hs⟩
    cases h
    exact hs
  · exact fun hs => ⟨_,_,rfl,rfl,fun c hc => (hb c hc).2,hs⟩

def envelope (s : Verifier) : ℕ :=
  let N := s.n+s.gs.length+2*s.n+3
  N+2+(4*s.gs.length+1+4*(2*s.n+3)+1)*(5+3*(N+2))

theorem query_sizes (s : Verifier) (p : F →+ Y) (bits : ℕ → Y → Bool) (k j : ℕ)
    (i : F × F) (hj : j ≤ s.n) :
    (queries s p bits k j i).length = k ∧
    ∀ x ∈ queries s p bits k j i, x.length ≤ envelope s := by
  refine ⟨by simp [queries],?_⟩
  intro x hx
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp hx
  have hm := mask_bound (fun l' => bits l (p (i.2 * i.1^l'))) j
  exact hash_query_size s _ (fun m h => (hm.2 m h).trans_le hj) (hm.1.trans hj)

variable [DecidableEq Y] {q : ℕ}

def enumerate (s : Verifier) (d : ℕ) (e : Fin q ≃ F) (p : F →+ Y)
    (bits : ℕ → Y → Bool) (k : ℕ) (comp : List (List Bool) → Y) :=
  decode (replies e p (fun j i => comp (queries s p bits k j i))) d

def Excludes (bits : ℕ → Y → Bool) (k L : ℕ) (comp : List (List Bool) → Y) : Prop :=
  ∀ xs : List (List Bool), xs.length = k → (∀ x ∈ xs, x.length ≤ L) →
    ¬ ∀ l, ∀ hl : l < xs.length, (bits l (comp xs) = true ↔ SAT xs[l])

theorem inclusion (s : Verifier) (d : ℕ) (hd : d ≤ s.n) (e : Fin q ≃ F) (p : F →+ Y)
    (bits : ℕ → Y → Bool) (k : ℕ) (comp : List (List Bool) → Y)
    (hz : ∀ l < k, bits l 0 = false)
    (ha : ∀ l < k, ∀ u v, bits l (u+v) = (bits l u != bits l v))
    (hc : Excludes bits k (envelope s) comp)
    (z : List Bool) (hf : feasible s d z) (hu : ∀ x, feasible s d x → x = z) :
    z ∈ enumerate s d e p bits k comp := by
  have len : z.length = d := by
    obtain ⟨w,hw,rfl⟩ := hf
    rw [List.length_take,hw.1,Nat.min_eq_left hd]
  unfold enumerate
  rw [← len]
  apply singleton_survives _ _ _ (feasible s d) z hf hu (fun v l => bits l v) k
  intro j _ hj i eq
  have jd : j ≤ d := hj.trans_eq len
  have js := jd.trans hd
  obtain ⟨hl,hs⟩ := query_sizes s p bits k j i js
  apply hc _ hl hs
  intro l h
  have lk := h.trans_eq hl
  refine (eq l lk).trans ?_
  simp only [queries,List.getElem_map,List.getElem_range]
  have hm := mask_bound (fun l' => bits l (p (i.2 * i.1^l'))) j
  rw [query_sat _ _ (fun m h => (hm.2 m h).trans_le js)]
  constructor
  · rintro ⟨_,⟨w,hw,rfl⟩,hb⟩
    rw [List.take_take,Nat.min_eq_left jd] at hb
    exact ⟨w,hw,(computes p i _ (hz l lk) (ha l lk) w j).trans hb⟩
  · rintro ⟨w,hw,hb⟩
    refine ⟨w.take d,⟨w,hw,rfl⟩,?_⟩
    rw [List.take_take,Nat.min_eq_left jd]
    exact (computes p i _ (hz l lk) (ha l lk) w j).symm.trans hb


/-- The ordinary threshold applies to the actual maximum length. -/
def maxLen : List (List Bool) → ℕ
  | [] => 0
  | x::xs => max x.length (maxLen xs)

def Threshold (g : ℕ → ℕ) (bits : ℕ → Y → Bool) (comp : List (List Bool) → Y) : Prop :=
  ∀ xs, g (maxLen xs) ≤ xs.length →
    ¬ ∀ l, ∀ hl : l < xs.length, (bits l (comp xs) = true ↔ SAT xs[l])

omit [DecidableEq Y] [AddCommGroup Y] in
theorem threshold_adapter (g : ℕ → ℕ) (bits : ℕ → Y → Bool) (comp : List (List Bool) → Y)
    (h : Threshold g bits comp) (k L : ℕ) (sched : ∀ n ≤ L, g n ≤ k) :
    Excludes bits k L comp := by
  intro xs hl hb
  apply h
  rw [hl]
  apply sched
  clear hl
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rw [maxLen]
    exact max_le (hb x (by simp)) (ih (fun y hy => hb y (by simp [hy])))

/-- Unary lengths and coordinate tags give slack linear in the arity. -/
def pad (H i : ℕ) (x : List Bool) : List Bool :=
  encodeNat i ++ encodeNat x.length ++ x ++ List.replicate (H-(i+2*x.length+2)) false

def unpack (s : List Bool) : Option (ℕ × List Bool) := do
  let (i,r) ← parseNat s
  let (n,t) ← parseNat r
  return (i,t.take n)

def PaddedSAT (s : List Bool) : Prop :=
  ∃ i x, s = pad s.length i x ∧ i+2*x.length+2 ≤ s.length ∧ SAT x

theorem unpack_pad (H i : ℕ) (x : List Bool) : unpack (pad H i x) = some (i,x) := by
  simp [unpack,pad,List.append_assoc,nat_roundtrip]

theorem pad_length (H i : ℕ) (x : List Bool) (room : i+2*x.length+2 ≤ H) :
    (pad H i x).length = H := by
  simp [pad,encodeNat]
  omega

theorem pad_truth (H i : ℕ) (x : List Bool) (room : i+2*x.length+2 ≤ H) :
    PaddedSAT (pad H i x) ↔ SAT x := by
  constructor
  · rintro ⟨j,y,h,_,hy⟩
    have e := congrArg unpack h
    rw [unpack_pad,unpack_pad] at e
    cases e
    exact hy
  · intro hx
    refine ⟨i,x,?_,?_,hx⟩ <;> rw [pad_length H i x room]
    exact room

def padded (H : ℕ) (xs : List (List Bool)) := xs.mapIdx (pad H)

theorem distinct (H : ℕ) (xs : List (List Bool)) : (padded H xs).Nodup := by
  apply List.nodup_iff_injective_get.mpr
  intro i j h
  have e := congrArg unpack h
  change unpack (xs.mapIdx (pad H))[i.val] = unpack (xs.mapIdx (pad H))[j.val] at e
  simp only [List.getElem_mapIdx,unpack_pad,Option.some.injEq,Prod.mk.injEq] at e
  exact Fin.ext e.1


def ExactAt (H k : ℕ) (bits : ℕ → Y → Bool) (comp : List (List Bool) → Y) : Prop :=
  ∀ xs : List (List Bool), xs.length = k → xs.Nodup → (∀ x ∈ xs, x.length = H) →
    ¬ ∀ l, ∀ hl : l < xs.length, (bits l (comp xs) = true ↔ PaddedSAT xs[l])

omit [DecidableEq Y] [AddCommGroup Y] in
theorem exact_adapter (H k L : ℕ) (bits : ℕ → Y → Bool) (comp : List (List Bool) → Y)
    (h : ExactAt H k bits comp) (room : k+2*L+2 ≤ H) :
    Excludes bits k L (fun xs => comp (padded H xs)) := by
  intro xs hl hb eq
  have length : (padded H xs).length = xs.length := by simp [padded]
  have fits (i : ℕ) (hi : i < xs.length) : i+2*xs[i].length+2 ≤ H := by
    have := hb _ (List.getElem_mem hi)
    omega
  apply h _ (length.trans hl) (distinct H xs)
  · intro x hx
    obtain ⟨l,hh,rfl⟩ := List.mem_iff_getElem.mp hx
    simp only [padded,List.getElem_mapIdx]
    exact pad_length _ _ _ (fits l (hh.trans_eq length))
  · intro l h'
    have lt := h'.trans_eq length
    apply (eq l lt).trans
    simp only [padded,List.getElem_mapIdx]
    exact (pad_truth _ _ _ (fits l lt)).symm

def output (s : Verifier) (d : ℕ) (e : Fin q ≃ F) (p : F →+ Y)
    (bits : ℕ → Y → Bool) (k : ℕ) (comp : List (List Bool) → Y) :=
  (enumerate s d e p bits k comp).sort (· ≤ ·)

theorem enumeration_spec [Fintype F] [DecidableEq F] [Fintype Y]
    (s : Verifier) (d : ℕ) (hd : d ≤ s.n) (e : Fin q ≃ F) (p : F →+ Y)
    (sur : Function.Surjective p) (size : 4*d*(Fintype.card Y)^2 ≤ q)
    (hY : 2 ≤ Fintype.card Y)
    (bits : ℕ → Y → Bool) (k : ℕ) (comp : List (List Bool) → Y)
    (hz : ∀ l < k, bits l 0 = false)
    (ha : ∀ l < k, ∀ u v, bits l (u+v) = (bits l u != bits l v))
    (hc : Excludes bits k (envelope s) comp) :
    let out := output s d e p bits k comp
    out.length < 2*(Fintype.card Y)^2 ∧
    (∀ x ∈ out, x.length = d) ∧
    (∀ z, feasible s d z → (∀ x, feasible s d x → x = z) → z ∈ out) := by
  simp only [output,Finset.mem_sort,Finset.length_sort]
  refine ⟨?_,fun x hx => decode_width _ _ _ hx,
    inclusion s d hd e p bits k comp hz ha hc⟩
  cases d with
  | zero =>
    simp only [enumerate, decode, Finset.card_singleton]
    have := Nat.pow_le_pow_left hY 2
    omega
  | succ j => exact survivor_bound e p sur _ j size hY

end ProjectedCensusFV2Masks

#print axioms ProjectedCensusFV2Masks.mask_bound
#print axioms ProjectedCensusFV2Masks.parity_sum
#print axioms ProjectedCensusFV2Masks.computes
#print axioms ProjectedCensusFV2Masks.query_sat
#print axioms ProjectedCensusFV2Masks.query_sizes
#print axioms ProjectedCensusFV2Masks.inclusion
#print axioms ProjectedCensusFV2Masks.threshold_adapter
#print axioms ProjectedCensusFV2Masks.unpack_pad
#print axioms ProjectedCensusFV2Masks.pad_length
#print axioms ProjectedCensusFV2Masks.pad_truth
#print axioms ProjectedCensusFV2Masks.distinct
#print axioms ProjectedCensusFV2Masks.exact_adapter
#print axioms ProjectedCensusFV2Masks.enumeration_spec
