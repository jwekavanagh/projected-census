module
public import Init

/-! Appendix A.2. Prefix deletion with a cover of the forced label tuple.
Indices are natural numbers below 2^t, with bits in little-endian order. -/
@[expose] public section
namespace ProjectedCensusFV2Short


abbrev Word := List Bool
abbrev Group := List Word
abbrev Cover := Group → List Nat

def Live (n : Nat) (accept : Word → Bool) (x : Word) : Prop :=
  ∃ w, w.length = n ∧ accept w = true ∧ w.take x.length = x

def Side (n : Nat) (accept : Word → Bool) (G : Group) (j : Nat) (b : Bool) : Prop :=
  ∃ i, ∃ hi : i < G.length, Live n accept G[i] ∧ i.testBit j = b

def Correct (n t : Nat) (accept : Word → Bool) (C : Cover) : Prop :=
  ∀ G : Group, G.length = 2^t → ∀ i < G.length,
    (∀ j < t, ∀ b, Side n accept G j b ↔ i.testBit j = b) →
    (C G).length < 2^t ∧ i ∈ C G

def omitted (m : Nat) (xs : List Nat) : Nat :=
  ((List.range m).find? (fun i => decide (i ∉ xs))).getD 0

theorem count (m : Nat) (xs : List Nat) (h : ∀ i < m, i ∈ xs) : m ≤ xs.length := by
  induction m generalizing xs with
  | zero => omega
  | succ m ih =>
    have mem := h m (by omega)
    have a := ih (xs.erase m) (fun i hi =>
      (List.mem_erase_of_ne (by omega : i ≠ m)).mpr (h i (by omega)))
    rw [List.length_erase_of_mem mem] at a
    have := List.length_pos_of_mem mem
    omega

theorem omitted_spec (m : Nat) (xs : List Nat) (small : xs.length < m) :
    omitted m xs < m ∧ omitted m xs ∉ xs := by
  unfold omitted
  cases h : (List.range m).find? (fun i => decide (i ∉ xs)) with
  | none =>
    have le := count m xs (fun i hi => by
      have := List.find?_eq_none.mp h i (List.mem_range.mpr hi)
      simpa using this)
    omega
  | some i =>
    have hit := List.find?_some h
    exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some h),by simpa using hit⟩

def victim (t : Nat) (C : Cover) (xs : Group) :=
  omitted (2^t) ((C (xs.take (2^t))).take (2^t-1))

theorem victim_lt (t : Nat) (C : Cover) (xs : Group) : victim t C xs < 2^t := by
  apply (omitted_spec _ _ _).1
  rw [List.length_take]
  have := Nat.two_pow_pos t
  omega

theorem remains (xs : Group) (i k : Nat) (hi : i < xs.length) (hk : k < xs.length)
    (ne : i ≠ k) : xs[i] ∈ xs.eraseIdx k := by
  have len := List.length_eraseIdx_of_lt hk
  apply List.mem_iff_getElem.mpr
  by_cases lt : i < k
  · exact ⟨i,by omega,List.getElem_eraseIdx_of_lt _ lt⟩
  · refine ⟨i-1,by omega,?_⟩
    rw [List.getElem_eraseIdx_of_ge _ (by omega)]
    simp [show i-1+1 = i by omega]

def Has (n : Nat) (accept : Word → Bool) (xs : Group) :=
  ∃ x ∈ xs, Live n accept x

theorem delete (n t : Nat) (accept : Word → Bool) (C : Cover) (ok : Correct n t accept C)
    (xs : Group) (large : 2^t ≤ xs.length) (live : Has n accept xs) :
    Has n accept (xs.eraseIdx (victim t C xs)) := by
  let G := xs.take (2^t)
  let k := victim t C xs
  have gl : G.length = 2^t := by simp [G,Nat.min_eq_left large]
  have kg : k < G.length := by rw [gl]; exact victim_lt _ _ _
  have kx : k < xs.length := by omega
  apply Classical.byContradiction
  intro none
  have sole (i : Nat) (hi : i < xs.length) (hl : Live n accept xs[i]) : i = k :=
    Classical.byContradiction (fun ne => none ⟨_,remains xs i k hi kx ne,hl⟩)
  obtain ⟨x,hx,hl⟩ := live
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
  have eq := sole i hi hl
  subst i
  have forced (j : Nat) (_ : j < t) (b : Bool) : Side n accept G j b ↔ k.testBit j = b := by
    constructor
    · rintro ⟨l,lh,lv,e⟩
      have lx : l < xs.length := by omega
      have eq := sole l lx (by simpa [G] using lv)
      rwa [← eq]
    · intro e
      exact ⟨k,kg,by simpa [G] using hl,e⟩
  obtain ⟨small,mem⟩ := ok G gl k kg forced
  have a : (C G).take (2^t-1) = C G := List.take_of_length_le (by omega)
  have miss : k ∉ (C G).take (2^t-1) :=
    (omitted_spec _ _ (by rw [a];exact small)).2
  exact miss (by rwa [a])

def trim (t : Nat) (C : Cover) : Nat → Group → Group
  | 0, xs => xs
  | fuel+1, xs =>
    if 2^t ≤ xs.length then trim t C fuel (xs.eraseIdx (victim t C xs)) else xs

theorem trim_bound (t : Nat) (C : Cover) (fuel : Nat) (xs : Group) (h : xs.length ≤ fuel) :
    trim t C fuel xs ⊆ xs ∧ (trim t C fuel xs).length < 2^t := by
  induction fuel generalizing xs with
  | zero =>
    have := Nat.two_pow_pos t
    exact ⟨fun _ a => a,by rw [trim];omega⟩
  | succ fuel ih =>
    rw [trim]
    split
    · next le =>
      have len := List.length_eraseIdx_of_lt (Nat.lt_of_lt_of_le (victim_lt t C xs) le)
      have r := ih (xs.eraseIdx (victim t C xs)) (by omega)
      exact ⟨fun _ a => List.eraseIdx_subset (r.1 a),r.2⟩
    · exact ⟨fun _ a => a,by omega⟩

theorem trim_live (n t : Nat) (accept : Word → Bool) (C : Cover) (ok : Correct n t accept C)
    (fuel : Nat) (xs : Group) (live : Has n accept xs) : Has n accept (trim t C fuel xs) := by
  induction fuel generalizing xs with
  | zero => exact live
  | succ k ih =>
    rw [trim]
    split
    · next le => exact ih _ (delete n t accept C ok xs le live)
    · exact live

def grow (xs : Group) := xs.flatMap fun x => [x ++ [false],x ++ [true]]

theorem grow_length (xs : Group) : (grow xs).length = 2*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold grow at ih
    simp [grow,ih,Nat.mul_add,Nat.add_comm]
    omega

theorem grow_live (n : Nat) (accept : Word → Bool) (xs : Group) (live : Has n accept xs)
    (short : ∀ x ∈ xs, x.length < n) : Has n accept (grow xs) := by
  obtain ⟨x,hx,w,hw,ha,he⟩ := live
  have h : x.length < w.length := by rw [hw];exact short x hx
  refine ⟨x ++ [w[x.length]],List.mem_flatMap.mpr ⟨x,hx,?_⟩,w,hw,ha,?_⟩
  · cases w[x.length] <;> simp
  · simp only [List.length_append,List.length_singleton,List.take_succ_eq_append_getElem h,he]

def prefixes (t : Nat) (C : Cover) : Nat → Group
  | 0 => [[]]
  | j+1 =>
    let xs := grow (prefixes t C j)
    trim t C xs.length xs

theorem widths (t : Nat) (C : Cover) (j : Nat) :
    ∀ x ∈ prefixes t C j, x.length = j := by
  induction j with
  | zero => simp [prefixes]
  | succ j ih =>
    intro x hx
    have hm := (trim_bound t C _ (grow (prefixes t C j)) (Nat.le_refl _)).1 hx
    obtain ⟨y,hy,h⟩ := List.mem_flatMap.mp hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> simp [ih y hy]

theorem cap (t : Nat) (ht : 0 < t) (C : Cover) (j : Nat) : (prefixes t C j).length < 2^t := by
  cases j with
  | zero => exact Nat.pow_lt_pow_right (by decide : 1 < 2) ht
  | succ j => exact (trim_bound t C _ (grow (prefixes t C j)) (Nat.le_refl _)).2

theorem survival (n t : Nat) (accept : Word → Bool) (C : Cover) (ok : Correct n t accept C)
    (w : Word) (hw : w.length = n) (ha : accept w = true) (j : Nat) (hj : j ≤ n) :
    Has n accept (prefixes t C j) := by
  induction j with
  | zero => exact ⟨[],by simp [prefixes],w,hw,ha,rfl⟩
  | succ j ih =>
    apply trim_live n t accept C ok
    exact grow_live _ _ _ (ih (by omega)) (fun x hx => by rw [widths t C j x hx];omega)

def search (n t : Nat) (accept : Word → Bool) (C : Cover) :=
  (prefixes t C n).find? accept

theorem search_spec (n t : Nat) (accept : Word → Bool) (C : Cover) (ok : Correct n t accept C) :
    (∀ w, search n t accept C = some w → w.length = n ∧ accept w = true) ∧
    (search n t accept C = none ↔ ¬ ∃ w, w.length = n ∧ accept w = true) := by
  refine ⟨fun w h => ⟨widths t C n w (List.mem_of_find?_eq_some h),List.find?_some h⟩,?_⟩
  rw [search,List.find?_eq_none]
  constructor
  · rintro h ⟨w,hw,ha⟩
    obtain ⟨x,hx,v,hv,hva,e⟩ := survival n t accept C ok w hw ha n (Nat.le_refl _)
    rw [widths t C n x hx,← hv,List.take_length] at e
    exact h x hx (e ▸ hva)
  · exact fun h x hx a => h ⟨x,widths t C n x hx,a⟩

def testSide (accept : Word → Bool) (G : Group) (j : Nat) (b : Bool) (w : Word) :=
  accept w && (List.range G.length).any fun i =>
    let x := G[i]?.getD []
    (i.testBit j == b) && (w.take x.length == x)

theorem testSide_spec (n : Nat) (accept : Word → Bool) (G : Group) (j : Nat) (b : Bool) :
    Side n accept G j b ↔ ∃ w, w.length = n ∧ testSide accept G j b w = true := by
  simp only [testSide,Bool.and_eq_true,List.any_eq_true,List.mem_range,beq_iff_eq]
  constructor
  · rintro ⟨i,hi,⟨w,hw,ha,e⟩,v⟩
    exact ⟨w,hw,ha,i,hi,v,by simpa [List.getElem?_eq_getElem hi] using e⟩
  · rintro ⟨w,hw,ha,i,hi,v,e⟩
    exact ⟨i,hi,⟨w,hw,ha,by simpa [List.getElem?_eq_getElem hi] using e⟩,v⟩

/-- Instrument the recursion with one cover call per deletion. -/
def measuredTrim (t : Nat) (C : Cover) : Nat → Group → Group × Nat
  | 0, xs => (xs,0)
  | fuel+1, xs =>
    if 2^t ≤ xs.length then
      let r := measuredTrim t C fuel (xs.eraseIdx (victim t C xs))
      (r.1,r.2+1)
    else (xs,0)

theorem measuredTrim_spec (t : Nat) (C : Cover) (fuel : Nat) (xs : Group) :
    (measuredTrim t C fuel xs).1 = trim t C fuel xs ∧
    (measuredTrim t C fuel xs).2 ≤ fuel := by
  induction fuel generalizing xs with
  | zero => exact ⟨rfl,Nat.le_refl _⟩
  | succ fuel ih =>
    rw [measuredTrim,trim]
    split
    · exact ⟨(ih _).1,Nat.succ_le_succ (ih _).2⟩
    · exact ⟨rfl,Nat.zero_le _⟩

def measured (t : Nat) (C : Cover) : Nat → Group × Nat
  | 0 => ([[]],0)
  | j+1 =>
    let prev := measured t C j
    let xs := grow prev.1
    let r := measuredTrim t C xs.length xs
    (r.1,prev.2+r.2)

theorem cover_calls (t : Nat) (ht : 0 < t) (C : Cover) (n : Nat) :
    (measured t C n).1 = prefixes t C n ∧
    (measured t C n).2 ≤ n*(2*2^t) := by
  induction n with
  | zero => simp [measured,prefixes]
  | succ n ih =>
    simp only [measured,ih.1,prefixes]
    have h := measuredTrim_spec t C (grow (prefixes t C n)).length (grow (prefixes t C n))
    refine ⟨h.1,?_⟩
    rw [Nat.succ_mul]
    apply Nat.add_le_add ih.2
    exact Nat.le_trans h.2 (by rw [grow_length];have := cap t ht C n;omega)

def output (n t d : Nat) (accept : Word → Bool) (C : Cover) :=
  ((search n t accept C).map (List.take d)).toList

theorem output_spec (n t d : Nat) (accept : Word → Bool) (C : Cover)
    (ok : Correct n t accept C) (z : Word)
    (feasible : ∃ w, w.length = n ∧ accept w = true ∧ w.take d = z)
    (unique : ∀ w : Word, w.length = n → accept w = true → w.take d = z) :
    output n t d accept C = [z] := by
  obtain ⟨w,hw,ha,_⟩ := feasible
  obtain ⟨sound,complete⟩ := search_spec n t accept C ok
  unfold output
  cases h : search n t accept C with
  | none => exact (complete.mp h ⟨w,hw,ha⟩).elim
  | some v =>
    have hv := sound v h
    simp [unique v hv.1 hv.2]

/- Appendix A.2 only assumes computability of the arity function.
Scan all candidates and keep explicit fixed-width entries. The actual
arity is used in the proof and is absent from the code. -/
def bound (M c : Nat) := ((M+2).log2 + 1)*c

theorem alphabet_bound (M c t : Nat) (h : t ≤ bound M c) :
    2^t ≤ (2*(M+2))^c := by
  apply Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) h)
  rw [bound,Nat.pow_mul,Nat.pow_succ 2 (M+2).log2,Nat.mul_comm 2 (M+2)]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.log2_self_le (n := M+2) (by omega))) _

def trial (M n d : Nat) (accept : Word → Bool) (C : Nat → Cover)
    (long : Nat → Group) (t : Nat) :=
  if (2^t)^2 < M then output n t d accept (C t) else long t

def sweep (M c n d : Nat) (accept : Word → Bool) (C : Nat → Cover)
    (long : Nat → Group) (cap : Nat) :=
  (List.range (bound M c)).flatMap fun j =>
    ((trial M n d accept C long (j+1)).take cap).filter fun x => decide (x.length = d)

theorem sweep_size (M c n d : Nat) (accept : Word → Bool) (C : Nat → Cover)
    (long : Nat → Group) (cap : Nat) :
    (sweep M c n d accept C long cap).length ≤ bound M c * cap ∧
    ∀ w ∈ sweep M c n d accept C long cap, w.length = d := by
  constructor
  · have h (xs : List Nat) (f : Nat → Group) (le : ∀ j, (f j).length ≤ cap) :
        (xs.flatMap f).length ≤ xs.length * cap := by
      induction xs with
      | nil => simp
      | cons x xs ih =>
        rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
        have := le x
        omega
    unfold sweep
    simpa only [List.length_range] using h (List.range (bound M c))
      (fun j => ((trial M n d accept C long (j+1)).take cap).filter fun x => decide (x.length = d))
      (fun j => Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_take];omega))
  · intro w hw
    obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hw
    exact of_decide_eq_true (List.mem_filter.mp hj).2

theorem sweep_complete (M c n d : Nat) (accept : Word → Bool) (C : Nat → Cover)
    (long : Nat → Group) (cap : Nat) (positive : 0 < cap) (t : Nat) (ht : 0 < t)
    (upper : t ≤ bound M c) (z : Word) (hz : z.length = d)
    (feasible : ∃ w, w.length = n ∧ accept w = true ∧ w.take d = z)
    (unique : ∀ w : Word, w.length = n → accept w = true → w.take d = z)
    (short_ok : (2^t)^2 < M → Correct n t accept (C t))
    (long_ok : M ≤ (2^t)^2 → z ∈ long t ∧ (long t).length ≤ cap) :
    z ∈ sweep M c n d accept C long cap := by
  refine List.mem_flatMap.mpr ⟨t-1,List.mem_range.mpr (by omega),?_⟩
  rw [show t-1+1 = t by omega]
  apply List.mem_filter.mpr
  refine ⟨?_,decide_eq_true hz⟩
  unfold trial
  split
  · next h =>
    rw [output_spec n t d accept (C t) (short_ok h) z feasible unique,
      List.take_of_length_le (by simp;omega)]
    simp
  · next h =>
    have ok := long_ok (by omega)
    rw [List.take_of_length_le ok.2]; exact ok.1
end ProjectedCensusFV2Short
#print axioms ProjectedCensusFV2Short.count
#print axioms ProjectedCensusFV2Short.omitted_spec
#print axioms ProjectedCensusFV2Short.victim_lt
#print axioms ProjectedCensusFV2Short.remains
#print axioms ProjectedCensusFV2Short.delete
#print axioms ProjectedCensusFV2Short.trim_bound
#print axioms ProjectedCensusFV2Short.trim_live
#print axioms ProjectedCensusFV2Short.grow_length
#print axioms ProjectedCensusFV2Short.grow_live
#print axioms ProjectedCensusFV2Short.widths
#print axioms ProjectedCensusFV2Short.cap
#print axioms ProjectedCensusFV2Short.survival
#print axioms ProjectedCensusFV2Short.search_spec
#print axioms ProjectedCensusFV2Short.testSide_spec
#print axioms ProjectedCensusFV2Short.measuredTrim_spec
#print axioms ProjectedCensusFV2Short.cover_calls
#print axioms ProjectedCensusFV2Short.output_spec
#print axioms ProjectedCensusFV2Short.alphabet_bound
#print axioms ProjectedCensusFV2Short.sweep_size
#print axioms ProjectedCensusFV2Short.sweep_complete
