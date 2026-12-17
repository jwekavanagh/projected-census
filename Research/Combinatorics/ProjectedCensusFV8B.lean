module
public import Research.Combinatorics.ProjectedCensusFV8

/-! FV8-B candidates: executable finite greedy selection, a discrete stopping
bound, and explicit remapping for one-copy circuit composition. No complexity
class collapse is asserted here. -/
@[expose] public section
namespace ProjectedCensusFV8B
open ProjectedCensusFV8
open scoped BigOperators

-- A finite executable maximum scan, with a fixed initial label.
def bestLabel {K : ℕ} (score : Fin K → ℕ) (d : Fin K) : List (Fin K) → Fin K
  | [] => d
  | j :: js =>
    let b := bestLabel score d js
    if score b ≤ score j then j else b

theorem bestLabel_ge {K : ℕ} (score : Fin K → ℕ) (d : Fin K)
    (ls : List (Fin K)) (j : Fin K) (hj : j ∈ ls) :
    score j ≤ score (bestLabel score d ls) := by
  induction ls with
  | nil => simp at hj
  | cons x xs ih =>
    simp only [bestLabel]
    split
    next h =>
      rcases List.mem_cons.mp hj with he | he
      · subst j; exact le_rfl
      · exact le_trans (ih he) h
    next h =>
      rcases List.mem_cons.mp hj with he | he
      · subst j; exact le_of_lt (lt_of_not_ge h)
      · exact ih he

-- Remaining rows are explicit finite record indices; a is the incidence table.
def hitCount {R K : ℕ} (a : Fin R → Fin K → Bool)
    (S : Finset (Fin R)) (j : Fin K) : ℕ :=
  (S.filter fun i => a i j = true).card

def removeHits {R K : ℕ} (a : Fin R → Fin K → Bool)
    (S : Finset (Fin R)) (j : Fin K) : Finset (Fin R) :=
  S.filter fun i => a i j ≠ true

def selectLabel {R K : ℕ} (a : Fin R → Fin K → Bool)
    (d : Fin K) (S : Finset (Fin R)) : Fin K :=
  bestLabel (hitCount a S) d (List.ofFn fun j : Fin K => j)

theorem selectLabel_max {R K : ℕ} (a : Fin R → Fin K → Bool)
    (d : Fin K) (S : Finset (Fin R)) (j : Fin K) :
    hitCount a S j ≤ hitCount a S (selectLabel a d S) := by
  unfold selectLabel
  apply bestLabel_ge
  simp

-- Partition of the rows into those hit and not hit.
theorem removeHits_card {R K : ℕ} (a : Fin R → Fin K → Bool)
    (S : Finset (Fin R)) (j : Fin K) :
    hitCount a S j + (removeHits a S j).card = S.card := by
  exact Finset.card_filter_add_card_filter_not (s := S) (fun i => a i j = true)

theorem hitCount_sum {R K : ℕ} (a : Fin R → Fin K → Bool)
    (S : Finset (Fin R)) (j : Fin K) :
    hitCount a S j = ∑ i ∈ S, (if a i j = true then 1 else 0) := by
  classical
  unfold hitCount
  rw [Finset.sum_ite]
  simp

-- Average bound on the actual remaining records, not on the original count.
theorem selectLabel_average {R K D : ℕ} (a : Fin R → Fin K → Bool)
    (d : Fin K) (S : Finset (Fin R))
    (hrow : ∀ i, (∑ j : Fin K, if a i j = true then 1 else 0) = D) :
    S.card * D ≤ K * hitCount a S (selectLabel a d S) := by
  classical
  have htotal : (∑ j : Fin K, hitCount a S j) = S.card * D := by
    simp only [hitCount_sum]
    rw [Finset.sum_comm]
    simp [hrow, Nat.mul_comm]
  have hle : (∑ j : Fin K, hitCount a S j) ≤
      ∑ _j : Fin K, hitCount a S (selectLabel a d S) := by
    apply Finset.sum_le_sum
    intro j _
    exact selectLabel_max a d S j
  rw [htotal] at hle
  simpa using hle

def remaining {R K : ℕ} (a : Fin R → Fin K → Bool) (d : Fin K)
    (initial : Finset (Fin R)) : ℕ → Finset (Fin R)
  | 0 => initial
  | t+1 => let S := remaining a d initial t; removeHits a S (selectLabel a d S)

-- Do not add dummy labels once there are no records left.
def chosen {R K : ℕ} (a : Fin R → Fin K → Bool) (d : Fin K)
    (initial : Finset (Fin R)) : ℕ → Finset (Fin K)
  | 0 => ∅
  | t+1 =>
    let S := remaining a d initial t
    if S = ∅ then chosen a d initial t
    else insert (selectLabel a d S) (chosen a d initial t)

theorem chosen_card_le {R K : ℕ} (a : Fin R → Fin K → Bool) (d : Fin K)
    (initial : Finset (Fin R)) (t : ℕ) : (chosen a d initial t).card ≤ t := by
  induction t with
  | zero => simp [chosen]
  | succ t ih =>
    simp only [chosen]
    split
    · omega
    · have h := Finset.card_insert_le (a := selectLabel a d (remaining a d initial t))
          (s := chosen a d initial t)
      omega

theorem remaining_iff {R K : ℕ} (a : Fin R → Fin K → Bool) (d : Fin K)
    (initial : Finset (Fin R)) (i : Fin R) (t : ℕ) :
    i ∈ remaining a d initial t ↔
      i ∈ initial ∧ ∀ j ∈ chosen a d initial t, a i j ≠ true := by
  induction t with
  | zero => simp [remaining, chosen]
  | succ t ih =>
    by_cases he : remaining a d initial t = ∅
    · have hnone : ¬ i ∈ remaining a d initial t := by simp [he]
      have hrhs : ¬ (i ∈ initial ∧ ∀ j ∈ chosen a d initial t, a i j ≠ true) :=
        fun h => hnone (ih.mpr h)
      have hleft : remaining a d initial (t+1) = ∅ := by
        simp [remaining, removeHits, he]
      have hchosen : chosen a d initial (t+1) = chosen a d initial t := by
        simp [chosen, he]
      rw [hleft, hchosen]
      constructor
      · intro h
        simp at h
      · intro h
        exact (hrhs h).elim
    · simp only [remaining, chosen, he, if_false, removeHits, Finset.mem_filter, ih]
      constructor
      · rintro ⟨⟨hi, hold⟩, hnew⟩
        refine ⟨hi, ?_⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with h | h
        · subst j; exact hnew
        · exact hold j h
      · rintro ⟨hi, hall⟩
        refine ⟨⟨hi, ?_⟩, hall _ (Finset.mem_insert_self _ _)⟩
        intro j hj
        exact hall j (Finset.mem_insert_of_mem hj)

theorem remaining_step {R K D : ℕ} (a : Fin R → Fin K → Bool) (d : Fin K)
    (initial : Finset (Fin R)) (hD : D ≤ K)
    (hrow : ∀ i, (∑ j : Fin K, if a i j = true then 1 else 0) = D) (t : ℕ) :
    K * (remaining a d initial (t+1)).card ≤ (K-D) * (remaining a d initial t).card := by
  let S := remaining a d initial t
  let j := selectLabel a d S
  have hc := removeHits_card a S j
  have ha := selectLabel_average a d S hrow
  have hhit : hitCount a S j ≤ S.card := by omega
  have hsub : S.card - hitCount a S j = (removeHits a S j).card := by omega
  have h := greedy_step S.card K D (hitCount a S j) hD hhit ha
  rw [hsub] at h
  exact h

-- Logarithmic termination without real exponentials. In b rounds with bD >= K,
-- the integer contraction halves the remaining record count.
theorem block_potential (K D : ℕ) (r : ℕ → ℕ) (hD : D ≤ K)
    (hmono : ∀ i, r (i+1) ≤ r i)
    (hstep : ∀ i, K * r (i+1) ≤ (K-D) * r i) (u t : ℕ) :
    K * r (u+t) + t*D*r (u+t) ≤ K*r u := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hm : r (u+(t+1)) ≤ r (u+t) := by simpa [Nat.add_assoc] using hmono (u+t)
    have hs : K*r (u+(t+1)) ≤ (K-D)*r (u+t) := by
      simpa [Nat.add_assoc] using hstep (u+t)
    have hd : (K-D)*r (u+t) + D*r (u+t) = K*r (u+t) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hD]
    have hm1 := Nat.mul_le_mul_left D hm
    have hm2 := Nat.mul_le_mul_left (t*D) hm
    have he : (t+1)*D*r (u+(t+1)) = t*D*r (u+(t+1)) + D*r (u+(t+1)) := by ring
    rw [he]
    omega

theorem block_halves (K D b : ℕ) (r : ℕ → ℕ) (hK : 0<K) (hD : D ≤ K)
    (hb : K ≤ b*D) (hmono : ∀ i, r (i+1) ≤ r i)
    (hstep : ∀ i, K*r (i+1) ≤ (K-D)*r i) (u : ℕ) :
    2*r (u+b) ≤ r u := by
  have h := block_potential K D r hD hmono hstep u b
  have hb' := Nat.mul_le_mul_right (r (u+b)) hb
  have hh : K * (2*r (u+b)) ≤ K*r u := by
    have he : K * (2*r (u+b)) = K*r (u+b) + K*r (u+b) := by ring
    rw [he]
    omega
  exact Nat.le_of_mul_le_mul_left hh hK

theorem blocks_decay (K D b : ℕ) (r : ℕ → ℕ) (hK : 0<K) (hD : D ≤ K)
    (hb : K ≤ b*D) (hmono : ∀ i, r (i+1) ≤ r i)
    (hstep : ∀ i, K*r (i+1) ≤ (K-D)*r i) (h : ℕ) :
    2^h * r (b*h) ≤ r 0 := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hh := block_halves K D b r hK hD hb hmono hstep (b*h)
    have he : b*(h+1) = b*h+b := by ring
    rw [he, pow_succ, Nat.mul_assoc]
    exact le_trans (Nat.mul_le_mul_left (2^h) hh) ih

theorem greedy_hits_all {R K D b h : ℕ} (a : Fin R → Fin K → Bool) (d : Fin K)
    (initial : Finset (Fin R)) (hD : D ≤ K) (hb : K ≤ b*D)
    (hsmall : initial.card < 2^h)
    (hrow : ∀ i, (∑ j : Fin K, if a i j = true then 1 else 0) = D) :
    (chosen a d initial (b*h)).card ≤ b*h ∧
    (chosen a d initial (b*h)).card ≤ K ∧
    ∀ i ∈ initial, ∃ j ∈ chosen a d initial (b*h), a i j = true := by
  classical
  let r : ℕ → ℕ := fun t => (remaining a d initial t).card
  have hmono : ∀ t, r (t+1) ≤ r t := by
    intro t
    change (removeHits a (remaining a d initial t)
        (selectLabel a d (remaining a d initial t))).card ≤ (remaining a d initial t).card
    exact Finset.card_le_card (Finset.filter_subset _ _)
  have hstep : ∀ t, K*r (t+1) ≤ (K-D)*r t := remaining_step a d initial hD hrow
  have hK : 0<K := by
    have hd := d.isLt
    omega
  have hdecay := blocks_decay K D b r hK hD hb hmono hstep h
  have hr0 : r 0 = initial.card := rfl
  have hr : r (b*h) = 0 := by
    by_contra hn
    have hh := Nat.mul_le_mul_left (2^h) (show 1 ≤ r (b*h) by omega)
    rw [Nat.mul_one] at hh
    omega
  refine ⟨chosen_card_le a d initial _, ?_, ?_⟩
  · simpa using (Finset.card_le_card (Finset.subset_univ (chosen a d initial (b*h))))
  · intro i hi
    by_contra hn
    have hall : ∀ j ∈ chosen a d initial (b*h), a i j ≠ true := by
      intro j hj ht
      exact hn ⟨j, hj, ht⟩
    have hm := (remaining_iff a d initial i (b*h)).mpr ⟨hi, hall⟩
    have hc : 0 < r (b*h) := Finset.card_pos.mpr ⟨i, hm⟩
    omega

-- A computable integer budget. The factor b is at most K/D+1.
def roundBudget (K D R : ℕ) : ℕ := (K/D+1)*(Nat.log 2 R+1)

theorem greedy_budget {R K D : ℕ} (a : Fin R → Fin K → Bool) (d : Fin K)
    (initial : Finset (Fin R)) (hDpos : 0<D) (hD : D≤K)
    (hrow : ∀ i, (∑ j : Fin K, if a i j = true then 1 else 0) = D) :
    (chosen a d initial (roundBudget K D initial.card)).card ≤ roundBudget K D initial.card ∧
    (chosen a d initial (roundBudget K D initial.card)).card ≤ K ∧
    ∀ i ∈ initial, ∃ j ∈ chosen a d initial (roundBudget K D initial.card), a i j = true := by
  have hdiv := Nat.div_add_mod K D
  have hmod := Nat.mod_lt K hDpos
  have he : (K/D+1)*D = D*(K/D)+D := by ring
  have hb : K ≤ (K/D+1)*D := by rw [he]; omega
  have hs : initial.card < 2^(Nat.log 2 initial.card+1) :=
    Nat.lt_pow_succ_log_self (by decide : 1<2) initial.card
  exact greedy_hits_all a d initial hD hb hs hrow

-- Executable table lookup; indices past the end are rejected.
def tableLookup {α : Type} : List α → ℕ → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, i+1 => tableLookup xs i

theorem table_lookup_sound {α : Type} (xs : List α) (i : ℕ) (x : α)
    (h : tableLookup xs i = some x) : i < xs.length ∧ x ∈ xs := by
  induction xs generalizing i with
  | nil => simp [tableLookup] at h
  | cons y ys ih =>
    cases i with
    | zero =>
      have he : y = x := by simpa [tableLookup] using h
      subst x
      simp
    | succ i =>
      obtain ⟨hi, hm⟩ := ih i (by simpa [tableLookup] using h)
      exact ⟨by simpa using Nat.succ_lt_succ hi, List.mem_cons_of_mem _ hm⟩

theorem table_lookup_complete {α : Type} (xs : List α) (x : α) (h : x ∈ xs) :
    ∃ i < xs.length, tableLookup xs i = some x := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with he | hm
    · subst x
      exact ⟨0, by simp, rfl⟩
    · obtain ⟨i, hi, hv⟩ := ih hm
      refine ⟨i+1, ?_, ?_⟩
      · simpa using Nat.succ_lt_succ hi
      · exact hv

def tableDecode {α F X : Type} (xs : List α) (decode : α → F → X)
    (i : ℕ) (f : F) : Option X := (tableLookup xs i).map (fun x => decode x f)

theorem table_decode_coverage {α F X : Type} (xs : List α) (decode : α → F → X)
    (A : X → Prop) (slots : ℕ) (hcap : xs.length ≤ slots) :
    (∃ i < slots, ∃ f : F, ∃ x : X, tableDecode xs decode i f = some x ∧ A x) ↔
    (∃ a ∈ xs, ∃ f : F, A (decode a f)) := by
  constructor
  · rintro ⟨i, hi, f, x, hx, hA⟩
    cases he : tableLookup xs i with
    | none => simp [tableDecode, he] at hx
    | some a =>
      have hmem := (table_lookup_sound xs i a he).2
      have hv : decode a f = x := by simpa [tableDecode, he] using hx
      refine ⟨a, hmem, f, ?_⟩
      rw [hv]
      exact hA
  · rintro ⟨a, ha, f, hA⟩
    obtain ⟨i, hi, hval⟩ := table_lookup_complete xs a ha
    exact ⟨i, lt_of_lt_of_le hi hcap, f, decode a f, by simp [tableDecode, hval], hA⟩

-- Explicit input map and offset for every old gate wire.
def wireMap (oldInputs base : ℕ) (inputs : List ℕ) (i : ℕ) : ℕ :=
  if i < oldInputs then (inputs[i]?).getD 0 else base + (i-oldInputs)

theorem wireMap_valid (n base t : ℕ) (inputs : List ℕ)
    (hin : ∀ i<n, wireMap n base inputs i < base) (i : ℕ) (hi : i<n+t) :
    wireMap n base inputs i < base+t := by
  by_cases h : i<n
  · have := hin i h; omega
  · simp [wireMap, h]; omega

theorem remap_valid (gates : List Gate) (f : ℕ → ℕ) (n base : ℕ)
    (hf : ∀ t i, i < n+t → f i < base+t) (hw : wellFormed n gates) :
    wellFormed base (gates.map fun g => g.rename f) := by
  induction gates generalizing n base with
  | nil => simp [wellFormed]
  | cons g gs ih =>
    rcases hw with ⟨hg, hgs⟩
    change (g.rename f).valid base ∧ wellFormed (base+1) (gs.map fun g => g.rename f)
    constructor
    · have h0 : ∀ i, i<n → f i<base := by
        intro i hi; simpa using hf 0 i (by simpa using hi)
      cases g with
      | constant b => trivial
      | binary i j b00 b01 b10 b11 => exact ⟨h0 i hg.1, h0 j hg.2⟩
    · refine ih (n := n+1) (base := base+1) ?_ hgs
      intro t i hi
      have h := hf (t+1) i (by omega)
      omega

-- Input and output wire semantics, with an injective offset on newly made gates.
def Related (f : ℕ → ℕ) (old new : List Bool) : Prop :=
  ∀ i < old.length, f i < new.length ∧ readWire new (f i) = readWire old i

theorem readWire_append_left (w : List Bool) (b : Bool) (i : ℕ) (hi : i<w.length) :
    readWire (w++[b]) i = readWire w i := by
  simp only [readWire, List.getElem?_append_left hi]

theorem readWire_append_last (w : List Bool) (b : Bool) :
    readWire (w++[b]) w.length = b := by
  simp [readWire, List.getElem?_append_right (Nat.le_refl w.length)]

theorem related_extend (f : ℕ → ℕ) (old new : List Bool) (b : Bool)
    (hr : Related f old new) (hf : f old.length = new.length) :
    Related f (old++[b]) (new++[b]) := by
  intro i hi
  have hi' : i < old.length+1 := by simpa using hi
  by_cases h : i<old.length
  · obtain ⟨hb, he⟩ := hr i h
    constructor
    · simp only [List.length_append, List.length_singleton]; omega
    · rw [readWire_append_left new b (f i) hb, readWire_append_left old b i h, he]
  · have he : i = old.length := by omega
    subst i
    rw [hf]
    simp [readWire_append_last]

theorem remap_eval (gates : List Gate) (f : ℕ → ℕ) (old new : List Bool)
    (hr : Related f old new) (hw : wellFormed old.length gates)
    (hf : ∀ j, f (old.length+j) = new.length+j) :
    Related f (run old gates) (run new (gates.map fun g => g.rename f)) := by
  induction gates generalizing old new with
  | nil => exact hr
  | cons g gs ih =>
    rcases hw with ⟨hg, hgs⟩
    have he : (g.rename f).eval (readWire new) = g.eval (readWire old) := by
      rw [gate_rename_eval]
      cases g with
      | constant b => rfl
      | binary i j b00 b01 b10 b11 =>
        have hi := (hr i hg.1).2
        have hj := (hr j hg.2).2
        simp [Gate.eval, hi, hj]
    simp only [List.map_cons, run, he]
    apply ih
    · apply related_extend f old new _ hr
      simpa using hf 0
    · simpa using hgs
    · intro j
      simpa [List.length_append, Nat.add_assoc] using hf (1+j)

theorem compose_remapped (old new : List Bool) (decoder verifier : List Gate)
    (inputs : List ℕ) (hw : wellFormed old.length verifier)
    (hr : Related (wireMap old.length (run new decoder).length inputs) old (run new decoder)) :
    let f := wireMap old.length (run new decoder).length inputs
    Related f (run old verifier)
      (run new (decoder ++ verifier.map fun g => g.rename f)) := by
  dsimp only
  rw [run_append]
  apply remap_eval _ _ _ _ hr hw
  intro j
  simp [wireMap, show ¬ old.length+j < old.length by omega]

theorem compose_valid (n oldInputs : ℕ) (decoder verifier : List Gate) (inputs : List ℕ)
    (hd : wellFormed n decoder) (hv : wellFormed oldInputs verifier)
    (hin : ∀ i < oldInputs, wireMap oldInputs (n+decoder.length) inputs i < n+decoder.length) :
    wellFormed n (decoder ++ verifier.map (fun g =>
      g.rename (wireMap oldInputs (n+decoder.length) inputs))) := by
  apply (wellFormed_append n _ _).mpr
  refine ⟨hd, ?_⟩
  refine remap_valid verifier _ oldInputs (n+decoder.length) ?_ hv
  intro t i hi
  exact wireMap_valid oldInputs (n+decoder.length) t inputs hin i hi

-- One-copy growth and a conservative fixed-width explicit encoding envelope.
theorem compose_size (decoder verifier : List Gate) (f : ℕ → ℕ) :
    (decoder ++ verifier.map fun g => g.rename f).length = decoder.length + verifier.length := by simp

theorem layer_growth (g : ℕ → ℕ) (L : ℕ) (hs : ∀ t, g (t+1) ≤ g t + L) (t : ℕ) :
    g t ≤ g 0 + t*L := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h := hs t
    have he : (t+1)*L = t*L+L := by ring
    rw [he]
    omega

-- Unary indices give a valid polynomial upper bound even without proving a
-- logarithmic binary encoding. This bounds a proposed encoding budget, not a compiler.
def encodingBudget (n g : ℕ) : ℕ := (g+1)*(2*(n+g)+10)

theorem fixed_envelope (n g m L G : ℕ) (hn : n ≤ m) (hg : g ≤ G+m*L) :
    encodingBudget n g ≤ (G+m*L+1)*(2*(m+G+m*L)+10) := by
  unfold encodingBudget
  apply Nat.mul_le_mul <;> omega

end ProjectedCensusFV8B

#print axioms ProjectedCensusFV8B.bestLabel_ge
#print axioms ProjectedCensusFV8B.selectLabel_max
#print axioms ProjectedCensusFV8B.removeHits_card
#print axioms ProjectedCensusFV8B.hitCount_sum
#print axioms ProjectedCensusFV8B.selectLabel_average
#print axioms ProjectedCensusFV8B.chosen_card_le
#print axioms ProjectedCensusFV8B.remaining_iff
#print axioms ProjectedCensusFV8B.remaining_step
#print axioms ProjectedCensusFV8B.block_potential
#print axioms ProjectedCensusFV8B.block_halves
#print axioms ProjectedCensusFV8B.blocks_decay
#print axioms ProjectedCensusFV8B.greedy_hits_all
#print axioms ProjectedCensusFV8B.greedy_budget
#print axioms ProjectedCensusFV8B.table_lookup_sound
#print axioms ProjectedCensusFV8B.table_lookup_complete
#print axioms ProjectedCensusFV8B.table_decode_coverage
#print axioms ProjectedCensusFV8B.wireMap_valid
#print axioms ProjectedCensusFV8B.remap_valid
#print axioms ProjectedCensusFV8B.readWire_append_left
#print axioms ProjectedCensusFV8B.readWire_append_last
#print axioms ProjectedCensusFV8B.related_extend
#print axioms ProjectedCensusFV8B.remap_eval
#print axioms ProjectedCensusFV8B.compose_remapped
#print axioms ProjectedCensusFV8B.compose_valid
#print axioms ProjectedCensusFV8B.compose_size
#print axioms ProjectedCensusFV8B.layer_growth
#print axioms ProjectedCensusFV8B.fixed_envelope
