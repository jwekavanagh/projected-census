module
public import Research.Combinatorics.ProjectedCensusFV2Bridge

/-! Appendix A.2 alternative. Every promised shortlist omits a label.
Only parity rows on the original circuit are needed. -/
@[expose] public section
namespace ProjectedCensusFV2Forced
open ProjectedCensusFV8 ProjectedCensusFV8C ProjectedCensusFV8D ProjectedCensusFV8G
open ProjectedCensusFV2Masks ProjectedCensusFV2Hash ProjectedCensusFV2Exact
open ProjectedCensusFV2Projection ProjectedCensusFV2E ProjectedCensusFV2Original
open ProjectedCensusFV2Search ProjectedCensusFV2Uniform

abbrev Cover := (t : ℕ) → Verifier → (Fin t → Row) → List (Coordinates t)

def ForcedAt (C : Cover) (s : Verifier) (t : ℕ) : Prop :=
  ∀ R : Fin t → Row, (∀ l, (R l).wires.length ≤ s.n ∧ ∀ j ∈ (R l).wires, j < s.n) →
    ∀ z : Coordinates t,
      (∀ l b, (∃ w, Accept s.n s.o s.gs w ∧ rowValue (readWire w) (R l) = b) ↔
        bit (z l) = b) →
      z ∈ C t s R ∧ (C t s R).length < 2^t

variable {t : ℕ}

def omitLabel (L : List (Coordinates t)) : Coordinates t :=
  ((vectors t).find? (fun z => decide (z ∉ L))).getD 0

theorem omitted (L : List (Coordinates t)) (small : L.length < 2^t) : omitLabel L ∉ L := by
  unfold omitLabel
  cases h : (vectors t).find? (fun z => decide (z ∉ L)) with
  | some z => simpa using List.find?_some h
  | none =>
    have sub : Finset.univ ⊆ L.toFinset := by
      intro x _
      have := List.find?_eq_none.mp h x (vectors_full x)
      simpa using this
    have le := (Finset.card_le_card sub).trans (List.toFinset_card_le L)
    rw [Finset.card_univ,coordinate_card] at le
    omega

variable {F : Type} [Field F] {q : ℕ}

def excluded (C : Cover) (s : Verifier) (p : F →+ Coordinates t) (j : ℕ) (i : F × F) :=
  omitLabel (C t s (fun l => row p i (fun z => bit (z l)) j))

theorem survives (C : Cover) (s : Verifier) (ok : ForcedAt C s t)
    (e : Fin q ≃ F) (p : F →+ Coordinates t) (d : ℕ) (hd : d ≤ s.n)
    (z : List Bool) (hf : feasible s d z) (hu : ∀ x, feasible s d x → x = z) :
    z ∈ decode (replies e p (excluded C s p)) d := by
  obtain ⟨w,hw,rfl⟩ := hf
  apply decode_contains_prefix _ w d (by rw [hw.1]; exact hd)
  intro j hj r hr
  by_cases j0 : j = 0
  · simp [replies,j0] at hr
  simp only [replies,j0,↓reduceIte] at hr
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  let R := fun l : Fin t => row p i (fun z => bit (z l)) j
  let u := hashMap p i (embedBits F j (w.take j))
  have eval (l : Fin t) (v : List Bool) (hv : Accept s.n s.o s.gs v) :
      rowValue (readWire v) (R l) = bit (u l) := by
    have eq := congrArg (List.take j) (hu _ ⟨v,hv,rfl⟩)
    simp only [List.take_take,Nat.min_eq_left hj] at eq
    exact (computes p i (fun z => bit (z l)) (by simp [bit])
      (fun _ _ => bit_sum _ _) v j).trans (by rw [eq])
  have h := ok R (by
    intro l
    have m := mask_bound (fun a => bit (p (i.2 * i.1^a) l)) j
    exact ⟨m.1.trans (hj.trans hd),fun a ha => (m.2 a ha).trans_le (hj.trans hd)⟩) u (by
    intro l b
    exact ⟨fun ⟨v,hv,hb⟩ => (eval l v hv).symm.trans hb,fun hb => ⟨w,hw,(eval l w hw).trans hb⟩⟩)
  change u ≠ omitLabel (C t s R)
  exact fun eq => omitted _ h.2 (eq ▸ h.1)

def trial (C : Cover) (s : Verifier) (d t : ℕ) (D : Data (dimension d t)) :=
  letI := D.field
  let p := coordinateProjection D.coords (dimension_bounds d t).1
  (decode (replies D.index p (excluded C s p)) d).sort (· ≤ ·)

theorem trial_spec (C : Cover) (s : Verifier) (d t : ℕ) (ht : 1 ≤ t)
    (D : Data (dimension d t)) :
    (trial C s d t D).length < 2*(2^t)^2 ∧
    (∀ x ∈ trial C s d t D, x.length = d) ∧
    (ForcedAt C s t → d ≤ s.n → ∀ z, feasible s d z →
      (∀ x, feasible s d x → x = z) → z ∈ trial C s d t D) := by
  let _ := D.field
  let _ := D.finite
  let _ := D.dec
  simp only [trial,Finset.length_sort,Finset.mem_sort]
  refine ⟨?_,fun x hx => decode_width _ _ _ hx,fun ok hd => survives C s ok _ _ d hd⟩
  cases d with
  | zero =>
    simp only [decode,Finset.card_singleton]
    have : 0 < (2^t : ℕ)^2 := by positivity
    omega
  | succ j =>
    rw [← coordinate_card t]
    apply survivor_bound _ _ (coordinateProjection_surjective _ _)
    · rw [coordinate_card]
      exact (dimension_bounds _ _).2.1
    · rw [coordinate_card]
      exact Nat.le_self_pow (by omega) 2

def sweep (C : Cover) (limit : Verifier → ℕ) : CircuitList :=
  fun s d => (List.range (limit s)).flatMap fun i =>
    trial C s d (i+1) (ProjectedCensusFV2Explicit.parameters d (i+1))

theorem sweep_cover (C : Cover) (limit : Verifier → ℕ)
    (ok : ∀ s, ∃ t, 1 ≤ t ∧ t ≤ limit s ∧ ForcedAt C s t) :
    Covers (sweep C limit) := by
  intro s d hd z hf hu
  obtain ⟨_ | t,ht,hl,h⟩ := ok s
  · omega
  exact List.mem_flatMap.mpr ⟨t,List.mem_range.mpr hl,
    (trial_spec C s d _ ht _).2.2 h hd z hf hu⟩

theorem sweep_size (C : Cover) (limit : Verifier → ℕ) (s : Verifier) (d : ℕ) :
    (sweep C limit s d).length ≤ limit s * (2*(2^limit s)^2) := by
  unfold sweep
  generalize he : limit s = n
  clear he
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.length_append,List.flatMap_singleton,
      Nat.succ_mul]
    apply Nat.add_le_add
    · exact ih.trans (by gcongr; omega)
    · exact (trial_spec C s d (n+1) (by omega) _).1.le

theorem logarithmic_sweep (C : Cover) (M : Verifier → ℕ) (a : ℕ)
    (ok : ∀ s, ∃ t, 1 ≤ t ∧ t ≤ ((M s+2).log2+1)*a ∧ ForcedAt C s t) :
    let E := sweep C (fun s => ((M s+2).log2+1)*a)
    Covers E ∧ (∀ s d, (E s d).length ≤ (M s+2)*a * (2*((2*(M s+2))^a)^2)) ∧
    ∀ x, (∀ w, search E x = some w → ValidWitness x w ∧ w.length ≤ x.length) ∧
      (search E x = none ↔ ¬ SAT x) := by
  intro E
  have cov : Covers E := sweep_cover C _ ok
  refine ⟨cov,?_,search_spec _ cov⟩
  intro s d
  apply (sweep_size C (fun s => ((M s+2).log2+1)*a) s d).trans
  apply Nat.mul_le_mul
  · apply Nat.mul_le_mul_right
    exact (Nat.log2_lt (n := M s+2) (by omega)).mpr Nat.lt_two_pow_self
  · rw [pow_mul, pow_succ 2 (M s+2).log2, Nat.mul_comm 2 (M s+2)]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.log2_self_le (n := M s+2) (by omega))) _) _)

end ProjectedCensusFV2Forced

#print axioms ProjectedCensusFV2Forced.ForcedAt
#print axioms ProjectedCensusFV2Forced.omitLabel
#print axioms ProjectedCensusFV2Forced.omitted
#print axioms ProjectedCensusFV2Forced.excluded
#print axioms ProjectedCensusFV2Forced.survives
#print axioms ProjectedCensusFV2Forced.trial
#print axioms ProjectedCensusFV2Forced.trial_spec
#print axioms ProjectedCensusFV2Forced.sweep
#print axioms ProjectedCensusFV2Forced.sweep_cover
#print axioms ProjectedCensusFV2Forced.sweep_size
#print axioms ProjectedCensusFV2Forced.logarithmic_sweep
