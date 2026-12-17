module
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Push

/-! Candidate combinatorial core of Section 6 and Appendix A. No complexity
or explicit encoding theorem is asserted. -/
@[expose] public section
namespace ProjectedCensusFV2G

-- Each pair is evaluated in a fixed canonical order. The Boolean win
-- relation abstracts the resulting tournament, with no self wins.
def wins {α : Type*} (U : Finset α) (beats : α → α → Bool) (x : α) : Nat :=
  (U.filter (fun y => beats x y=true)).card

theorem member_wins_more {α : Type*} [DecidableEq α] (U : Finset α)
    (member : α → Prop) [DecidablePred member] (beats : α → α → Bool)
    (hself : ∀ x, beats x x=false)
    (hcross : ∀ x y, member x → ¬ member y → beats x y=true ∧ beats y x=false)
    (x y : α) (hyU : y ∈ U) (hx : member x) (hy : ¬ member y) :
    wins U beats y < wins U beats x := by
  let N := U.filter (fun z => ¬ member z)
  have hyN : y ∈ N := Finset.mem_filter.mpr ⟨hyU,hy⟩
  have hsub : N ⊆ U.filter (fun z => beats x z=true) := by
    intro z hz
    obtain ⟨hzU,hzN⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hzU,(hcross x z hx hzN).1⟩
  have hsub' : U.filter (fun z => beats y z=true) ⊆ N.erase y := by
    intro z hz
    obtain ⟨hzU,hzW⟩ := Finset.mem_filter.mp hz
    apply Finset.mem_erase.mpr
    refine ⟨?_,Finset.mem_filter.mpr ⟨hzU,?_⟩⟩
    · intro he; subst z; rw [hself] at hzW; contradiction
    · intro hzM; rw [(hcross z y hzM hy).2] at hzW; contradiction
  have hl := Finset.card_le_card hsub
  have hu := Finset.card_le_card hsub'
  rw [Finset.card_erase_of_mem hyN] at hu
  have hn : 0 < N.card := Finset.card_pos.mpr ⟨y,hyN⟩
  unfold wins
  omega

-- Any proper shortlist of a finite universe omits a candidate.
theorem missing_of_card {α : Type*} [DecidableEq α]
    (U C : Finset α) (h : C.card < U.card) : ∃ x ∈ U, x ∉ C := by
  by_contra hn
  push Not at hn
  exact (not_lt_of_ge (Finset.card_le_card hn)) h

-- Comparator truth-table transfer: a finite family of possible true vectors
-- strictly smaller than the alphabet supplies a valid excluded vector.
theorem missing_is_valid {α : Type*} [DecidableEq α]
    (U C : Finset α) (truth : α) (ht : truth ∈ C) (h : C.card < U.card) :
    ∃ x ∈ U, x ≠ truth ∧ x ∉ C := by
  obtain ⟨x,hx,hn⟩ := missing_of_card U C h
  exact ⟨x,hx,fun he => hn (he.symm ▸ ht),hn⟩

-- Appendix A.2, short-tuple branch. A deleted prefix cannot be the sole
-- live prefix of its group, as the forced cover must include that index.
theorem pivotal_delete {α : Type*} [DecidableEq α] (S G : Finset α) (x : α)
    (Live : α → Prop) (hx : x ∈ G)
    (hcover : ∀ y ∈ G, Live y → (∀ z ∈ G, Live z → z=y) → y ≠ x)
    (hG : G ⊆ S) :
    (∃ y ∈ S, Live y) ↔ ∃ y ∈ S.erase x, Live y := by
  constructor
  · rintro ⟨y,hy,hly⟩
    by_cases he : y=x
    · subst y
      by_contra hn
      have hsole : ∀ z ∈ G, Live z → z=x := by
        intro z hz hlz
        by_contra hne
        exact hn ⟨z,Finset.mem_erase.mpr ⟨hne,hG hz⟩,hlz⟩
      exact hcover x hx hly hsole rfl
    · exact ⟨y,Finset.mem_erase.mpr ⟨he,hy⟩,hly⟩
  · rintro ⟨y,hy,hly⟩
    exact ⟨y,(Finset.mem_erase.mp hy).2,hly⟩

end ProjectedCensusFV2G
#print axioms ProjectedCensusFV2G.member_wins_more
#print axioms ProjectedCensusFV2G.missing_of_card
#print axioms ProjectedCensusFV2G.missing_is_valid
#print axioms ProjectedCensusFV2G.pivotal_delete
