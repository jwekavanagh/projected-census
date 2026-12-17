import Mathlib.Data.Finset.Card

namespace Research.ProjectedCensus

open Finset

/-- Labels are zero-based. The cut c keeps precisely the labels below c. -/
def cut (A : Finset ℕ) (c : ℕ) := A.filter (· < c)

theorem exact_cut (A : Finset ℕ) (d k : ℕ) (h : d ≤ (cut A k).card) :
    ∃ c ≤ k, (cut A c).card = d := by
  induction k with
  | zero =>
    have he : cut A 0 = ∅ := by ext; simp [cut]
    exact ⟨0, le_rfl, Nat.le_antisymm (by rw [he, card_empty]; omega) h⟩
  | succ k ih =>
    by_cases eq : (cut A (k+1)).card = d
    · exact ⟨k+1, le_rfl, eq⟩
    have sub : cut A (k+1) ⊆ insert k (cut A k) := by
      intro a ha
      obtain ⟨ham, lt⟩ := mem_filter.mp ha
      by_cases e : a = k
      · exact mem_insert.mpr (.inl e)
      · exact mem_insert.mpr (.inr (mem_filter.mpr ⟨ham, by omega⟩))
    have step := (card_le_card sub).trans (card_insert_le k (cut A k))
    obtain ⟨c, hc, hc'⟩ := ih (by omega)
    exact ⟨c, Nat.le.step hc, hc'⟩

def possible (A : Finset ℕ) (d c : ℕ) (T : Finset ℕ) : Prop :=
  T ⊆ cut A c ∧ T.card = d

/-- No soundness of reported candidates is assumed, only inclusion at unique outputs. -/
def covers (A : Finset ℕ) (d k : ℕ) (reply : ℕ → Finset ℕ → Prop) : Prop :=
  ∀ c ≤ k, ∀ T, possible A d c T →
    (∀ U, possible A d c U → U = T) → reply c T

theorem forced_record (A : Finset ℕ) (d k : ℕ) (reply : ℕ → Finset ℕ → Prop)
    (many : d ≤ (cut A k).card) (ok : covers A d k reply) :
    ∃ c ≤ k, reply c (cut A c) ∧ (cut A c).card = d := by
  obtain ⟨c, hc, eq⟩ := exact_cut A d k many
  refine ⟨c, hc, ok c hc _ ⟨Finset.Subset.refl _, eq⟩ ?_, eq⟩
  intro U hu
  exact eq_of_subset_of_card_le hu.1 (eq.trans hu.2.symm).le

variable {X I Y : Type*}

theorem witness_survives (S : Finset X) (π : I → X → ℕ) (d k : ℕ)
    (reply : I → ℕ → Finset ℕ → Prop) (chosen : I → ℕ → Prop)
    (spread : ∃ i, d ≤ (cut (S.image (π i)) k).card)
    (lists : ∀ i, covers (S.image (π i)) d k (reply i))
    (hit : ∀ i c, c ≤ k → ∀ T, reply i c T → T.card = d →
      ∃ a ∈ T, chosen i a) :
    ∃ x ∈ S, ∃ i, chosen i (π i x) := by
  obtain ⟨i, hi⟩ := spread
  obtain ⟨c, hc, hr, hd⟩ := forced_record _ d k _ hi (lists i)
  obtain ⟨a, ha, sel⟩ := hit i c hc _ hr hd
  obtain ⟨x, hx, hxa⟩ := mem_image.mp (mem_filter.mp ha).1
  exact ⟨x, hx, i, hxa.symm ▸ sel⟩

theorem decode_equivalence (S : Finset X) (π : I → X → ℕ) (d k : ℕ)
    (reply : I → ℕ → Finset ℕ → Prop) (chosen : I → ℕ → Prop)
    (decode : Y → Option X)
    (spread : S.Nonempty → ∃ i, d ≤ (cut (S.image (π i)) k).card)
    (lists : ∀ i, covers (S.image (π i)) d k (reply i))
    (hit : ∀ i c, c ≤ k → ∀ T, reply i c T → T.card = d →
      ∃ a ∈ T, chosen i a)
    (fibers : ∀ i x, chosen i (π i x) → ∃ y, decode y = some x) :
    S.Nonempty ↔ ∃ y x, decode y = some x ∧ x ∈ S := by
  constructor
  · intro hs
    obtain ⟨x, hx, i, sel⟩ := witness_survives S π d k reply chosen (spread hs) lists hit
    obtain ⟨y, hy⟩ := fibers i x sel
    exact ⟨y, x, hy, hx⟩
  · rintro ⟨_, x, _, hx⟩
    exact ⟨x, hx⟩

end Research.ProjectedCensus

#print axioms Research.ProjectedCensus.exact_cut
#print axioms Research.ProjectedCensus.forced_record
#print axioms Research.ProjectedCensus.witness_survives
#print axioms Research.ProjectedCensus.decode_equivalence
