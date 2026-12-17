module
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.List.TakeDrop

/-! Candidate finite-set implementation and correctness proof of the direct
prefix decoder (Section 5). The hash-family theorem and SAT query adapter
remain independent obligations. The finite sets below contain only live
candidates, not an enumerated satisfying set. -/
@[expose] public section
namespace ProjectedCensusFV2E

abbrev Reply (α β : Type) := (α → β) × β

def prune {α β : Type} [DecidableEq β] : List (Reply α β) → Finset α → Finset α
  | [], S => S
  | r::rs, S => prune rs (S.filter (fun x => r.1 x ≠ r.2))

theorem mem_prune {α β : Type} [DecidableEq β]
    (rs : List (Reply α β)) (S : Finset α) (x : α) :
    x ∈ prune rs S ↔ x ∈ S ∧ ∀ r ∈ rs, r.1 x ≠ r.2 := by
  induction rs generalizing S with
  | nil => simp [prune]
  | cons r rs ih =>
    rw [prune,ih,Finset.mem_filter]
    constructor
    · rintro ⟨⟨hx,hr⟩,ht⟩
      refine ⟨hx,?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with h | h
      · subst q; exact hr
      · exact ht q h
    · rintro ⟨hx,h⟩
      exact ⟨⟨hx,h r (by simp)⟩,fun q hq => h q (List.mem_cons_of_mem _ hq)⟩

-- A family that surjects on every large subset forces a small survivor set.
-- Replies can be arbitrary and mutually dependent.
theorem prune_card {α β : Type} [DecidableEq β]
    (rs : List (Reply α β)) (S : Finset α) (cap : Nat)
    (hfamily : ∀ T : Finset α, cap ≤ T.card →
      ∃ r ∈ rs, ∀ b : β, ∃ x ∈ T, r.1 x = b) :
    (prune rs S).card < cap := by
  by_contra hn
  obtain ⟨r,hr,honto⟩ := hfamily (prune rs S) (by omega)
  obtain ⟨x,hx,he⟩ := honto r.2
  exact ((mem_prune rs S x).mp hx).2 r hr he

def grow (S : Finset (List Bool)) : Finset (List Bool) :=
  S.image (fun x => x ++ [false]) ∪ S.image (fun x => x ++ [true])

theorem grow_contains (S : Finset (List Bool)) (x : List Bool) (b : Bool)
    (hx : x ∈ S) : x++[b] ∈ grow S := by
  cases b with
  | false => exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨x,hx,rfl⟩))
  | true => exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨x,hx,rfl⟩))

theorem grow_card (S : Finset (List Bool)) : (grow S).card ≤ 2*S.card := by
  unfold grow
  calc
    _ ≤ (S.image (fun x => x ++ [false])).card + (S.image (fun x => x ++ [true])).card := Finset.card_union_le _ _
    _ ≤ S.card+S.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2*S.card := by omega

def decode {β : Type} [DecidableEq β] (replies : Nat → List (Reply (List Bool) β)) :
    Nat → Finset (List Bool)
  | 0 => {[]}
  | j+1 => prune (replies (j+1)) (grow (decode replies j))

theorem decode_card {β : Type} [DecidableEq β]
    (replies : Nat → List (Reply (List Bool) β)) (cap j : Nat)
    (hfamily : ∀ T : Finset (List Bool), cap ≤ T.card →
      ∃ r ∈ replies (j+1), ∀ b : β, ∃ x ∈ T, r.1 x=b) :
    (decode replies (j+1)).card < cap :=
  prune_card _ _ _ hfamily

-- Prefix lengths, needed to invoke the actual hash family at exactly j bits.
theorem decode_width {β : Type} [DecidableEq β]
    (replies : Nat → List (Reply (List Bool) β)) (j : Nat)
    (x : List Bool) (hx : x ∈ decode replies j) : x.length=j := by
  induction j generalizing x with
  | zero =>
    have he : x=[] := by simpa [decode] using hx
    simp [he]
  | succ j ih =>
    have hg := ((mem_prune (replies (j+1)) (grow (decode replies j)) x).mp hx).1
    rcases Finset.mem_union.mp hg with hf | ht
    · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hf
      simp [ih y hy]
    · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp ht
      simp [ih y hy]

-- This version uses only the uniform hash-surjectivity guarantee on the
-- correct prefix length, rather than on arbitrary Boolean lists.
theorem decode_card_width {β : Type} [DecidableEq β]
    (replies : Nat → List (Reply (List Bool) β)) (cap j : Nat)
    (hfamily : ∀ T : Finset (List Bool), (∀ x ∈ T, x.length=j+1) → cap ≤ T.card →
      ∃ r ∈ replies (j+1), ∀ b : β, ∃ x ∈ T, r.1 x=b) :
    (decode replies (j+1)).card < cap := by
  by_contra hn
  let T := decode replies (j+1)
  obtain ⟨r,hr,honto⟩ := hfamily T (fun x hx => decode_width replies (j+1) x hx) (by dsimp [T]; omega)
  obtain ⟨x,hx,he⟩ := honto r.2
  change x ∈ prune (replies (j+1)) (grow (decode replies j)) at hx
  exact ((mem_prune _ _ _).mp hx).2 r hr he

theorem take_step (w : List Bool) (j : Nat) (hj : j < w.length) :
    ∃ b : Bool, w.take (j+1) = w.take j ++ [b] := by
  induction w generalizing j with
  | nil => simp at hj
  | cons a w ih =>
    cases j with
    | zero => exact ⟨a,rfl⟩
    | succ j =>
      obtain ⟨b,hb⟩ := ih j (by simpa using hj)
      refine ⟨b,?_⟩
      change a :: w.take (j+1) = a :: (w.take j ++ [b])
      rw [hb]

theorem decode_contains_prefix {β : Type} [DecidableEq β]
    (replies : Nat → List (Reply (List Bool) β)) (w : List Bool) (j : Nat)
    (hj : j ≤ w.length)
    (htruth : ∀ i ≤ j, ∀ r ∈ replies i, r.1 (w.take i) ≠ r.2) :
    w.take j ∈ decode replies j := by
  induction j with
  | zero => simp [decode]
  | succ j ih =>
    have hprev := ih (by omega) (fun i hi => htruth i (by omega))
    obtain ⟨b,hb⟩ := take_step w j (by omega)
    apply (mem_prune _ _ _).mpr
    refine ⟨?_,htruth (j+1) (by omega)⟩
    rw [hb]
    exact grow_contains _ _ _ hprev

theorem decode_contains_word {β : Type} [DecidableEq β]
    (replies : Nat → List (Reply (List Bool) β)) (w : List Bool)
    (htruth : ∀ i ≤ w.length, ∀ r ∈ replies i, r.1 (w.take i) ≠ r.2) :
    w ∈ decode replies w.length := by
  simpa using decode_contains_prefix replies w w.length le_rfl htruth

-- Query semantics under the singleton promise; existential witnesses may
-- be arbitrarily numerous. P denotes feasibility after existential projection.
theorem singleton_bit_truth (P : List Bool → Prop) (y : List Bool)
    (hy : P y) (hunique : ∀ z, P z → z=y)
    (h : List Bool → Bool) : (∃ z, P z ∧ h z=true) ↔ h y=true := by
  constructor
  · rintro ⟨z,hz,hb⟩
    rwa [hunique z hz] at hb
  · intro hb; exact ⟨y,hy,hb⟩

end ProjectedCensusFV2E
#print axioms ProjectedCensusFV2E.mem_prune
#print axioms ProjectedCensusFV2E.prune_card
#print axioms ProjectedCensusFV2E.grow_contains
#print axioms ProjectedCensusFV2E.grow_card
#print axioms ProjectedCensusFV2E.decode_card
#print axioms ProjectedCensusFV2E.decode_width
#print axioms ProjectedCensusFV2E.decode_card_width
#print axioms ProjectedCensusFV2E.take_step
#print axioms ProjectedCensusFV2E.decode_contains_prefix
#print axioms ProjectedCensusFV2E.decode_contains_word
#print axioms ProjectedCensusFV2E.singleton_bit_truth
