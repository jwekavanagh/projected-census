module
public import Research.Combinatorics.ProjectedCensusFV2Tuple

@[expose] public section
namespace ProjectedCensusFV2Affine
open ProjectedCensusFV2Hash ProjectedCensusFV2Projection ProjectedCensusFV2E
open ProjectedCensusFV2Exact ProjectedCensusFV2Appendix ProjectedCensusFV2Tuple
open ProjectedCensusFV8G ProjectedCensusFV2Original ProjectedCensusFV2Short
open ProjectedCensusFV2Masks ProjectedCensusFV2Uniform

variable {t k : ℕ}

def transform (D : Data t) (le : k ≤ t) (i : D.F × D.F) (z : Coordinates t) :=
  let _ := D.field
  affine (coordinateProjection D.coords le) i (D.coords.symm z)

def cover (D : Data t) (le : k ≤ t) (ans : D.F × D.F → Coordinates k) :=
  let _ := D.field
  let _ := D.finite
  let _ := D.dec
  let p := coordinateProjection D.coords le
  let S := prune ((seeds D.index).map (fun i => (affine p i,ans i))) Finset.univ
  ((List.ofFn D.index).filter (fun x => decide (x ∈ S))).map D.coords

theorem cover_spec (D : Data t) (le : k ≤ t) (hk : 0 < k)
    (ans : D.F × D.F → Coordinates k) :
    (cover D le ans).length < (2^k)^2 ∧
    ∀ z, (∀ i, transform D le i z ≠ ans i) → z ∈ cover D le ans := by
  let _ := D.field
  let _ := D.finite
  let _ := D.dec
  let p := coordinateProjection D.coords le
  have sur := coordinateProjection_surjective D.coords le
  have big : 2 ≤ Fintype.card (Coordinates k) := by
    rw [coordinate_card]
    exact Nat.le_self_pow (by omega) _
  let S := prune ((seeds D.index).map (fun i => (affine p i,ans i))) Finset.univ
  let xs := (List.ofFn D.index).filter (fun x => decide (x ∈ S))
  constructor
  · change (xs.map D.coords).length < _
    have nd : xs.Nodup := (List.nodup_ofFn.mpr D.index.injective).filter _
    have sub : xs.toFinset ⊆ S := by
      intro x hx
      exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hx)).2
    rw [List.length_map,← List.toFinset_card_of_nodup nd,← coordinate_card k]
    exact (Finset.card_le_card sub).trans_lt (affine_cap D.index p sur big ans)
  · intro z ok
    have mem := (affine_cover D.index p sur big ans (D.coords.symm z) ok).1
    exact List.mem_map.mpr ⟨D.coords.symm z,List.mem_filter.mpr
      ⟨List.mem_ofFn.mpr (D.index.surjective _),decide_eq_true mem⟩,D.coords.apply_symm_apply z⟩

def Joint (s : Verifier) (a : Task t) (z : Coordinates t) :=
  ∃ w : Fin t → Word, ∀ i, (w i).length = s.n ∧ check s a i (bit (z i)) (w i) = true

theorem unique_joint (s : Verifier) (a : Task t) (z : Coordinates t) (h : Forced s a z) :
    Joint s a z ∧ ∀ y, Joint s a y → y = z := by
  constructor
  · exact Classical.skolem.mp (fun i => (h i _).mpr rfl)
  · rintro y ⟨w,hw⟩
    funext i
    exact (show ∀ a b : ZMod 2, bit a = bit b → a = b by decide) _ _
      ((h i _).mp ⟨w i,hw i⟩).symm

def Query (s : Verifier) (a : Task t) (D : Data t) (le : k ≤ t)
    (i : D.F × D.F) (j : Fin k) : Prop :=
  ∃ y, Joint s a y ∧ bit (transform D le i y j) = true

theorem forced_cover (s : Verifier) (a : Task t) (D : Data t) (le : k ≤ t)
    (hk : 0 < k) (size : t = 8*k) (ans : D.F × D.F → Coordinates k)
    (ok : ∀ i, ¬ ∀ j, bit (ans i j) = true ↔ Query s a D le i j)
    (z : Coordinates t) (hz : Forced s a z) :
    (cover D le ans).length ≤ ProjectedCensusFV2Appendix.cap t ∧ z ∈ cover D le ans := by
  obtain ⟨len,inc⟩ := cover_spec D le hk ans
  obtain ⟨existsZ,unique⟩ := unique_joint s a z hz
  constructor
  · rw [cap_spec]
    apply (Nat.pow_le_pow_left len.le 4).trans
    rw [← pow_mul,← pow_mul,show k*(2*4) = t by omega]
  · apply inc
    intro i eq
    apply ok i
    intro j
    rw [← eq]
    exact ⟨fun b => ⟨z,existsZ,b⟩,fun ⟨y,hy,b⟩ => unique y hy ▸ b⟩

abbrev Answers := (s : Verifier) → (t : ℕ) → (ht : 0 < t) → Task t →
  (field t ht).F × (field t ht).F → Coordinates (t/8)

def oracle (ans : Answers) : Oracle :=
  fun s t a => if ht : 0 < t then
    cover (field t ht) (Nat.div_le_self t 8) (ans s t ht a)
  else []

def Exclusion (ans : Answers) (s : Verifier) (t : ℕ) (ht : 0 < t) :=
  ∀ (a : Task t), (match a with | .group G => G.length = 2^t | .point _ d _ => d ≤ s.n) →
    ∀ i, ¬ ∀ j, bit (ans s t ht a i j) = true ↔
      Query s a (field t ht) (Nat.div_le_self t 8) i j

theorem valid (ans : Answers) (s : Verifier) (ht : 0 < t) (eight : 8 ∣ t)
    (ok : Exclusion ans s t ht) : Valid (oracle ans) s t := by
  intro a ha z hz
  simp only [oracle,ht,↓reduceDIte]
  exact forced_cover s a _ _ (by omega) (by omega) _ (ok a ha) z hz

theorem reconstruction (M : Verifier → ℕ) (c : ℕ) (ans : Answers)
    (padding : ∀ s, (s.n+2)^20 ≤ M s)
    (ok : ∀ s, ∃ t, ∃ ht : 0 < t, 8 ∣ t ∧ t ≤ bound (M s) c ∧ Exclusion ans s t ht) :
    let E := ProjectedCensusFV2Tuple.decoder M c (oracle ans)
    Covers E ∧ (∀ s d, (E s d).length ≤ bound (M s) c * limit (M s) c ∧
      ∀ w ∈ E s d, w.length = d) ∧
    ∀ x, (∀ w, search E x = some w → ValidWitness x w ∧ w.length ≤ x.length) ∧
      (search E x = none ↔ ¬ SAT x) := by
  apply ProjectedCensusFV2Tuple.reconstruction M c _ padding
  intro s
  obtain ⟨t,ht,eight,le,ex⟩ := ok s
  exact ⟨t,ht,le,valid ans s ht eight ex⟩

end ProjectedCensusFV2Affine

#print axioms ProjectedCensusFV2Affine.transform
#print axioms ProjectedCensusFV2Affine.cover
#print axioms ProjectedCensusFV2Affine.cover_spec
#print axioms ProjectedCensusFV2Affine.Joint
#print axioms ProjectedCensusFV2Affine.unique_joint
#print axioms ProjectedCensusFV2Affine.Query
#print axioms ProjectedCensusFV2Affine.forced_cover
#print axioms ProjectedCensusFV2Affine.oracle
#print axioms ProjectedCensusFV2Affine.Exclusion
#print axioms ProjectedCensusFV2Affine.valid
#print axioms ProjectedCensusFV2Affine.reconstruction
