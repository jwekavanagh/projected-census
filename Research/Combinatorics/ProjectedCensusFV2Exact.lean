module
public import Research.Combinatorics.ProjectedCensusFV2Masks
public import Research.Combinatorics.ProjectedCensusFV2Projection
public import Research.Combinatorics.ProjectedCensusFV2Existence
public import Research.Combinatorics.ProjectedCensusFV2Inverse

@[expose] public section
namespace ProjectedCensusFV2Exact

open ProjectedCensusFV2Projection ProjectedCensusFV2Existence ProjectedCensusFV2Inverse
open ProjectedCensusFV2Masks ProjectedCensusFV2Hash ProjectedCensusFV2Original
open ProjectedCensusFV8 ProjectedCensusFV8C ProjectedCensusFV8D ProjectedCensusFV8G

def digit (b : Bool) : ZMod 2 := if b then 1 else 0

def bit (x : ZMod 2) : Bool := decide (x ≠ 0)

theorem digit_xor (a b : Bool) : digit (a != b) = digit a + digit b := by
  revert a b
  decide

theorem bit_sum (x y : ZMod 2) : bit (x+y) = (bit x != bit y) := by
  revert x y
  decide

def readBit {k : Nat} (i : Nat) (x : Coordinates k) : Bool :=
  if h : i < k then bit (x ⟨i,h⟩) else false

structure Data (b : Nat) where
  F : Type
  field : Field F
  finite : Fintype F
  dec : DecidableEq F
  two : letI := field; (1 : F) + 1 = 0
  index : Fin (2^b) ≃ F
  coords : letI := field; F ≃+ Coordinates b

theorem data_exists (b : Nat) (hb : 0 < b) : Nonempty (Data b) := by
  classical
  obtain ⟨F,field,finite,char,card,enc,inj,add⟩ := binary_field b hb
  let f : F → Coordinates b := fun x i => digit (enc x i)
  have fi : Function.Injective f := by
    intro x y h
    apply inj
    funext i
    have t : digit (enc x i) = digit (enc y i) := congrFun h i
    exact (show ∀ a b, digit a = digit b → a = b by decide) _ _ t
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fi, by rw [card, coordinate_card]⟩
  refine ⟨⟨F,field,finite,inferInstance,?_, (Fintype.equivFinOfCardEq card).symm,
    { Equiv.ofBijective f bij with map_add' := ?_ }⟩⟩
  · simpa only [Nat.cast_ofNat, one_add_one_eq_two] using (CharP.cast_eq_zero F 2)
  · intro x y
    funext i
    exact (congrArg digit (add x y i)).trans (digit_xor _ _)

def dimension (d k : Nat) := 2 + Nat.clog 2 (max 1 d) + k*2

theorem dimension_bounds (d k : Nat) :
    k ≤ dimension d k ∧ 4*d*(2^k)^2 ≤ 2^dimension d k ∧
      2^dimension d k ≤ 8*(max 1 d)*(2^k)^2 := by
  have lo : d ≤ scale (max 1 d) := (le_max_right _ _).trans (Nat.le_pow_clog (by decide) _)
  have hi : scale (max 1 d) ≤ 2 * max 1 d := by
    by_cases h : 1 < max 1 d
    · exact (scale_bounds _ h).2.le
    rw [show max 1 d = 1 by omega]
    decide
  unfold dimension
  refine ⟨by omega,?_⟩
  rw [pow_add, pow_add, pow_mul]
  exact ⟨Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 lo),
    Nat.mul_le_mul_right _ (by change 4 * scale (max 1 d) ≤ _; omega)⟩

def hashes (d k : Nat) (D : Data (dimension d k)) :
    List ((Fin d → Bool) → Coordinates k) :=
  letI := D.field
  (seeds D.index).map fun i x =>
    hashMap (coordinateProjection D.coords (dimension_bounds d k).1) i
      (fun j => if x j then 1 else 0)

theorem hash_family (d k : Nat) (hd : 1 ≤ d) (hk : 1 ≤ k) (D : Data (dimension d k)) :
    (hashes d k D).length ≤ 64*d^2*(2^k)^4 ∧
    (∀ h ∈ hashes d k D, ∀ x y, h (fun j => x j ^^ y j) = h x + h y) ∧
    ∀ T : Finset (Fin d → Bool), 2*(2^k)^2 ≤ T.card →
      ∃ h ∈ hashes d k D, ∀ z, ∃ x ∈ T, h x = z := by
  let _ := D.field
  let _ := D.finite
  let _ := D.dec
  obtain ⟨le,lo,hi⟩ := dimension_bounds d k
  rw [max_eq_right hd] at hi
  unfold hashes
  rw [List.length_map]
  refine ⟨seed_bound D.index _ hi,?_,?_⟩
  · intro h hh
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hh
    exact binary_add _ i D.two
  · intro T large
    let embed : (Fin d → Bool) → Fin d → D.F := fun x j => if x j then 1 else 0
    have inj : Function.Injective embed := by
      intro x y e
      funext j
      have := congrFun e j
      cases hx : x j <;> cases hy : y j <;> simp_all [embed]
    have size : 4*d*(Fintype.card (Coordinates k))^2 ≤ Fintype.card D.F := by
      rw [coordinate_card, ← Fintype.card_congr D.index, Fintype.card_fin]
      exact lo
    have big : 2 ≤ Fintype.card (Coordinates k) := by
      rw [coordinate_card]
      exact Nat.le_self_pow (by omega) 2
    obtain ⟨i,h⟩ := coordinate_spread D.coords le big size T embed inj.injOn
      (by rwa [coordinate_card])
    exact ⟨_,List.mem_map.mpr ⟨i,all_seeds D.index i,rfl⟩,h⟩

def candidates (s : Verifier) (d k : Nat) (D : Data (dimension d k))
    (comp : List (List Bool) → Coordinates k) : List (List Bool) :=
  letI := D.field
  output s d D.index (coordinateProjection D.coords (dimension_bounds d k).1)
    readBit k comp

theorem candidates_spec (s : Verifier) (d k : Nat) (hd : d ≤ s.n) (hk : 1 ≤ k)
    (D : Data (dimension d k)) (comp : List (List Bool) → Coordinates k)
    (hc : Excludes readBit k (envelope s) comp) :
    let out := candidates s d k D comp
    out.length < 2*(2^k)^2 ∧ (∀ x ∈ out, x.length = d) ∧
    (∀ z, feasible s d z → (∀ x, feasible s d x → x = z) → z ∈ out) := by
  let _ := D.field
  let _ := D.finite
  let _ := D.dec
  obtain ⟨le,lo,_⟩ := dimension_bounds d k
  simpa only [candidates,coordinate_card] using enumeration_spec s d hd D.index
    (coordinateProjection D.coords le) (coordinateProjection_surjective D.coords le)
    (by rwa [coordinate_card]) (by rw [coordinate_card]; exact Nat.le_self_pow (by omega) 2)
    readBit k comp (by intro l hl; simp [readBit,hl,bit])
    (by intro l hl u v; simp [readBit,hl,bit_sum]) hc

noncomputable def chosen (d k : Nat) : Data (dimension d k) :=
  Classical.choice (data_exists _ (by unfold dimension; omega))

noncomputable def circuit (arity : Verifier → Nat)
    (comp : (s : Verifier) → List (List Bool) → Coordinates (arity s)) : CircuitList :=
  fun s d => candidates s d _ (chosen d (arity s)) (comp s)

theorem circuit_cover (arity : Verifier → Nat) (positive : ∀ s, 1 ≤ arity s)
    (comp : (s : Verifier) → List (List Bool) → Coordinates (arity s))
    (ok : ∀ s, Excludes readBit (arity s) (envelope s) (comp s)) :
    Covers (circuit arity comp) := by
  intro s d hd
  exact (candidates_spec s d _ hd (positive s) (chosen d (arity s)) (comp s) (ok s)).2.2

end ProjectedCensusFV2Exact

#print axioms ProjectedCensusFV2Exact.digit
#print axioms ProjectedCensusFV2Exact.bit
#print axioms ProjectedCensusFV2Exact.digit_xor
#print axioms ProjectedCensusFV2Exact.bit_sum
#print axioms ProjectedCensusFV2Exact.readBit
#print axioms ProjectedCensusFV2Exact.Data
#print axioms ProjectedCensusFV2Exact.data_exists
#print axioms ProjectedCensusFV2Exact.dimension
#print axioms ProjectedCensusFV2Exact.dimension_bounds
#print axioms ProjectedCensusFV2Exact.hashes
#print axioms ProjectedCensusFV2Exact.hash_family
#print axioms ProjectedCensusFV2Exact.candidates
#print axioms ProjectedCensusFV2Exact.candidates_spec
#print axioms ProjectedCensusFV2Exact.chosen
#print axioms ProjectedCensusFV2Exact.circuit
#print axioms ProjectedCensusFV2Exact.circuit_cover
