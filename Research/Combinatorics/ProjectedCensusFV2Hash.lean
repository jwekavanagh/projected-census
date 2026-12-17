module
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Fintype.Prod
public import Research.Combinatorics.ProjectedCensusFV2D
public import Research.Combinatorics.ProjectedCensusFV2E

/-! Ordered-pair collision bounds for Section 5 and Appendix A.1.
The executable maps use a supplied finite field and additive projection.
The polynomial representation is used only for the root bound. -/

@[expose] public section
namespace ProjectedCensusFV2Hash
open Finset ProjectedCensusFV2D

variable {X Y I : Type} [DecidableEq Y]

def hits (T : Finset X) (h : X → Y) (z : Y) : ℚ :=
  ∑ x ∈ T, if h x = z then (1 : ℚ) else 0

def cost (T : Finset X) (h : X → Y) : ℚ :=
  ∑ x ∈ T, ∑ y ∈ T, if h x = h y then (1 : ℚ) else 0

theorem missing (T : Finset X) (h : X → Y) (B : Finset Y)
    (hb : ∀ x ∈ T, h x ∈ B) :
    (T.card : ℚ)^2 ≤ B.card * cost T h := by
  have a : ∑ z ∈ B, hits T h z = (T.card : ℚ) := by
    unfold hits
    rw [sum_comm]
    simp [sum_ite_eq, filter_eq_self.mpr hb]
  have b : ∑ z ∈ B, hits T h z ^ 2 = cost T h := by
    simp only [sq, hits, sum_mul, ite_mul, one_mul, zero_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro x hx
    rw [sum_ite_eq, ite_eq_left (hb x hx)]
    simp only [eq_comm]
  simpa only [a,b] using bin_second_moment B (hits T h)

theorem total [DecidableEq X] (T : Finset X) (S : Finset I) (H : I → X → Y)
    (r : ℚ) (hr : 0 ≤ r)
    (hp : ∀ x ∈ T, ∀ y ∈ T, x ≠ y →
      (∑ i ∈ S, if H i x = H i y then (1 : ℚ) else 0) ≤ S.card * r) :
    (∑ i ∈ S, cost T (H i)) ≤ (S.card : ℚ) * (T.card ^ 2 * r + T.card) := by
  unfold cost
  rw [sum_comm]
  calc
    _ ≤ ∑ x ∈ T, ∑ y ∈ T, ((S.card : ℚ) * r + if x = y then (S.card : ℚ) else 0) := by
      apply sum_le_sum
      intro x hx
      rw [sum_comm]
      apply sum_le_sum
      intro y hy
      by_cases e : x = y
      · subst y
        simp
        positivity
      · simpa [e] using hp x hx y hy e
    _ = _ := by
      simp [sum_add_distrib, sum_ite_eq, nsmul_eq_mul]
      ring


variable [Fintype Y]

theorem onto [DecidableEq X] (T : Finset X) (S : Finset I) (H : I → X → Y)
    (r : ℚ) (hr : 0 ≤ r) (hs : 0 < S.card) (ht : 0 < T.card)
    (hk : 2 ≤ Fintype.card Y)
    (gap : r + 1 / T.card < 1 / ((Fintype.card Y : ℚ) - 1))
    (hp : ∀ x ∈ T, ∀ y ∈ T, x ≠ y →
      (∑ i ∈ S, if H i x = H i y then (1 : ℚ) else 0) ≤ S.card * r) :
    ∃ i ∈ S, ∀ z, ∃ x ∈ T, H i x = z := by
  have m : 0 < (T.card : ℚ) := by positivity
  have k : 0 < (Fintype.card Y : ℚ) - 1 := by
    have : (2 : ℚ) ≤ Fintype.card Y := by exact_mod_cast hk
    linarith
  have g : (T.card : ℚ)^2*r + T.card < T.card^2 / ((Fintype.card Y : ℚ)-1) := by
    convert mul_lt_mul_of_pos_left gap (show (0 : ℚ) < (T.card : ℚ)^2 by positivity) using 1 <;>
      field_simp
  obtain ⟨i,hi,h⟩ := exists_below_average_bound S (fun i => cost T (H i)) _
    ((total T S H r hr hp).trans_lt (mul_lt_mul_of_pos_left g (by positivity)))
  refine ⟨i,hi,fun z => ?_⟩
  by_contra hn
  have b := missing T (H i) (univ.erase z) (fun x hx =>
    mem_erase.mpr ⟨fun e => hn ⟨x,hx,e⟩,mem_univ _⟩)
  rw [card_erase_of_mem (mem_univ _), card_univ, Nat.cast_sub (by omega), Nat.cast_one] at b
  exact (not_lt_of_ge b) (by rw [mul_comm]; exact (lt_div_iff₀ k).mp h)




variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [AddCommGroup Y]
open Polynomial
open scoped Polynomial

omit [DecidableEq F] in
theorem uniform (p : F →+ Y) (sur : Function.Surjective p) :
    (∑ b : F, if p b = 0 then (1 : ℚ) else 0) =
      (Fintype.card F : ℚ) / Fintype.card Y := by
  have eq (z : Y) : (∑ b : F, if p b = 0 then (1 : ℚ) else 0) =
      ∑ b : F, if p b = z then (1 : ℚ) else 0 := by
    obtain ⟨a,rfl⟩ := sur z
    apply Fintype.sum_equiv (Equiv.addRight a)
    intro b
    simp
  apply (eq_div_iff (by positivity : (Fintype.card Y : ℚ) ≠ 0)).mpr
  rw [mul_comm, ← nsmul_eq_mul, ← card_univ, ← sum_const]
  rw [sum_congr rfl (fun z _ => eq z), sum_comm]
  simp

omit [DecidableEq F] in
theorem scale (p : F →+ Y) (sur : Function.Surjective p) (u v : F) (ne : u ≠ v) :
    (∑ b : F, if p (b*u) = p (b*v) then (1 : ℚ) else 0) =
      (Fintype.card F : ℚ) / Fintype.card Y := by
  rw [← uniform p sur]
  apply Fintype.sum_equiv (Equiv.mulRight₀ (u-v) (sub_ne_zero.mpr ne))
  intro b
  simp [mul_sub, sub_eq_zero]

variable {d : ℕ}
noncomputable def poly (x : Fin d → F) : F[X] :=
  ∑ i : Fin d, monomial i.val (x i)

omit [Fintype F] [DecidableEq F] in
theorem read_poly (x : Fin d → F) (i : Fin d) : (poly x).coeff i.val = x i := by
  simp [poly, coeff_monomial, Finsupp.single_apply, Fin.val_inj]

theorem bad (x y : Fin d → F) (ne : x ≠ y) :
    (univ.filter fun a => (poly x).eval a = (poly y).eval a).card ≤ d - 1 := by
  have nz : poly x - poly y ≠ 0 := by
    intro e
    apply ne
    funext i
    rw [← read_poly x i, sub_eq_zero.mp e, read_poly]
  have deg (z : Fin d → F) : (poly z).natDegree ≤ d - 1 :=
    natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_monomial_le _).trans (by omega)
  have sub : (univ.filter fun a => (poly x).eval a = (poly y).eval a) ⊆
      (poly x - poly y).roots.toFinset := by
    intro a ha
    rw [Multiset.mem_toFinset, mem_roots nz, IsRoot.def, eval_sub, sub_eq_zero]
    exact (mem_filter.mp ha).2
  exact (card_le_card sub).trans ((Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans (natDegree_sub_le _ _ |>.trans (max_le (deg x) (deg y)))))

def hashMap (p : F →+ Y) (i : F × F) (x : Fin d → F) : Y :=
  p (i.2 * ∑ j, x j * i.1 ^ j.val)

omit [Fintype F] [DecidableEq F] [DecidableEq Y] [Fintype Y] in
theorem hash_eval (p : F →+ Y) (a b : F) (x : Fin d → F) :
    hashMap p (a,b) x = p (b * (poly x).eval a) := by
  simp [hashMap, poly, eval_finsetSum, eval_monomial]

theorem pairs (p : F →+ Y) (sur : Function.Surjective p)
    (size : 4*d*(Fintype.card Y)^2 ≤ Fintype.card F)
    (x y : Fin d → F) (ne : x ≠ y) :
    (∑ i : F × F, if hashMap p i x = hashMap p i y then (1 : ℚ) else 0) ≤
    (Fintype.card (F × F) : ℚ) * (1 / (Fintype.card Y : ℚ) + 1 / (4*(Fintype.card Y : ℚ)^2)) := by
  let Q : ℚ := Fintype.card F
  let K : ℚ := Fintype.card Y
  have kp : 0 < K := by unfold K; positivity
  have qp : 0 < Q := by unfold Q; positivity
  have sz : 4*(d : ℚ)*K^2 ≤ Q := by unfold K Q; exact_mod_cast size
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ a : F, (Q/K + (if (poly x).eval a = (poly y).eval a then (1 : ℚ) else 0)*Q) := by
      apply sum_le_sum
      intro a _
      simp only [hash_eval]
      split
      · next e =>
          rw [e]
          simpa [Q] using (le_add_of_nonneg_left (show 0 ≤ Q/K by positivity) : Q ≤ Q/K+Q)
      · next e => rw [scale p sur _ _ e, zero_mul, add_zero]
    _ ≤ Q*(Q/K) + d*Q := by
      rw [sum_add_distrib, ← sum_mul, sum_boole, sum_const, card_univ, nsmul_eq_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (bad x y ne).trans (Nat.sub_le d 1)) qp.le)
    _ ≤ _ := by
      rw [Fintype.card_prod, Nat.cast_mul]
      change Q*(Q/K) + d*Q ≤ Q*Q*(1/K + 1/(4*K^2))
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left sz qp.le]

theorem spread (p : F →+ Y) (sur : Function.Surjective p)
    (size : 4*d*(Fintype.card Y)^2 ≤ Fintype.card F) (hk : 2 ≤ Fintype.card Y)
    (T : Finset X) (encode : X → Fin d → F) (inj : Set.InjOn encode T)
    (large : 2*(Fintype.card Y)^2 ≤ T.card) :
    ∃ i : F × F, ∀ z : Y, ∃ x ∈ T, hashMap p i (encode x) = z := by
  classical
  have ht : 0 < T.card := lt_of_lt_of_le (by positivity) large
  obtain ⟨i,_,hi⟩ := onto T univ (fun i x => hashMap p i (encode x))
    (1/(Fintype.card Y : ℚ) + 1/(4*(Fintype.card Y : ℚ)^2))
    (by positivity) (by simp) ht hk
    (collision_gap _ _ (by exact_mod_cast hk) (by exact_mod_cast large))
    (fun x hx y hy ne => by
      rw [card_univ]
      exact pairs p sur size _ _ (fun e => ne (inj hx hy e)))
  exact ⟨i,hi⟩

def embedBits (F : Type) [Field F] (d : ℕ) (w : List Bool) (j : Fin d) : F :=
  if w[j.val]?.getD false then 1 else 0

omit [Fintype F] [DecidableEq F] in
theorem faithful (T : Finset (List Bool)) (hw : ∀ x ∈ T, x.length = d) :
    Set.InjOn (embedBits F d) T := by
  intro x hx y hy he
  apply List.ext_getElem ((hw x hx).trans (hw y hy).symm)
  intro j jx jy
  have h := congrFun he (⟨j, jx.trans_eq (hw x hx)⟩ : Fin d)
  simp [embedBits, List.getElem?_eq_getElem jx, List.getElem?_eq_getElem jy] at h
  cases a : x[j] <;> cases b : y[j] <;> simp_all

open ProjectedCensusFV2E


variable {q : ℕ}

def seeds (e : Fin q ≃ F) : List (F × F) :=
  (List.ofFn e).flatMap fun a => (List.ofFn e).map fun b => (a,b)

omit [Field F] [Fintype F] [DecidableEq F] in
theorem all_seeds (e : Fin q ≃ F) (i : F × F) : i ∈ seeds e := by
  obtain ⟨a,b⟩ := i
  exact List.mem_flatMap.mpr ⟨a,List.mem_ofFn.mpr (e.surjective a),
    List.mem_map.mpr ⟨b,List.mem_ofFn.mpr (e.surjective b),rfl⟩⟩

omit [Field F] [Fintype F] [DecidableEq F] in
theorem seed_count (e : Fin q ≃ F) : (seeds e).length = q*q := by
  simp [seeds, List.length_flatMap, Function.comp_def]

def replies (e : Fin q ≃ F) (p : F →+ Y) (ans : ℕ → F × F → Y) (j : ℕ) :
    List (Reply (List Bool) Y) :=
  if j = 0 then [] else (seeds e).map fun i => (fun x => hashMap p i (embedBits F j x), ans j i)

theorem survivor_bound (e : Fin q ≃ F) (p : F →+ Y) (sur : Function.Surjective p)
    (ans : ℕ → F × F → Y) (j : ℕ)
    (size : 4*(j+1)*(Fintype.card Y)^2 ≤ q) (hk : 2 ≤ Fintype.card Y) :
    (decode (replies e p ans) (j+1)).card < 2*(Fintype.card Y)^2 := by
  apply decode_card_width
  intro T hw large
  rw [← Fintype.card_fin q, Fintype.card_congr e] at size
  obtain ⟨i,h⟩ := spread p sur size hk T _ (faithful T hw) large
  unfold replies
  simp only [Nat.succ_ne_zero, ↓reduceIte]
  exact ⟨_, List.mem_map.mpr ⟨i,all_seeds e i,rfl⟩,h⟩

omit [Fintype F] [DecidableEq F] [Fintype Y] in
theorem singleton_survives (e : Fin q ≃ F) (p : F →+ Y)
    (ans : ℕ → F × F → Y) (P : List Bool → Prop) (w : List Bool)
    (hw : P w) (unique : ∀ x, P x → x = w)
    (bit : Y → ℕ → Bool) (k : ℕ)
    (exclude : ∀ j, 0 < j → j ≤ w.length → ∀ i, ¬ ∀ l < k,
      (bit (ans j i) l = true ↔ ∃ x, P x ∧
        bit (hashMap p i (embedBits F j (x.take j))) l = true)) :
    w ∈ decode (replies e p ans) w.length := by
  apply decode_contains_word
  intro j hj r hr
  have h : j ≠ 0 := by intro e0; simp [replies, e0] at hr
  simp only [replies, h, ↓reduceIte] at hr
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  intro eq
  apply exclude j (by omega) hj i
  intro l _
  change hashMap p i (embedBits F j (w.take j)) = ans j i at eq
  rw [← eq]
  exact (singleton_bit_truth P w hw unique
    (fun x => bit (hashMap p i (embedBits F j (x.take j))) l)).symm


/-- Appendix A.1 uses the tighter cap K². The affine shifts cancel in every
pair comparison, so only uniformity under nonzero scaling is needed. -/
def affine (p : F →+ Y) (i : F × F) (x : F) : Y := p (i.1*x+i.2)

theorem affine_spread (p : F →+ Y) (sur : Function.Surjective p)
    (hk : 2 ≤ Fintype.card Y) (T : Finset F) (large : (Fintype.card Y)^2 ≤ T.card) :
    ∃ i : F × F, ∀ z : Y, ∃ x ∈ T, affine p i x = z := by
  have ht : 0 < T.card := lt_of_lt_of_le (by positivity) large
  have k : (2 : ℚ) ≤ Fintype.card Y := by exact_mod_cast hk
  have kp : 0 < (Fintype.card Y : ℚ) - 1 := by linarith
  have g : 1/(Fintype.card Y : ℚ) + 1/T.card < 1/((Fintype.card Y : ℚ)-1) := by
    have l : (Fintype.card Y : ℚ)^2 ≤ T.card := by exact_mod_cast large
    apply lt_of_le_of_lt (add_le_add (le_refl _) (one_div_le_one_div_of_le (by positivity) l))
    field_simp
    linarith
  have bp (x : F) (_ : x ∈ T) (y : F) (_ : y ∈ T) (ne : x ≠ y) :
      (∑ i : F × F, if affine p i x = affine p i y then (1 : ℚ) else 0) ≤
      ((univ : Finset (F × F)).card : ℚ) * (1 / (Fintype.card Y : ℚ)) := by
    rw [Fintype.sum_prod_type, sum_comm]
    simp only [affine, map_add, add_left_inj, scale p sur x y ne, sum_const,
      card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]
    exact le_of_eq (by ring)
  obtain ⟨i,_,hi⟩ := onto T univ (affine p) _ (by positivity) (by simp) ht hk g bp
  exact ⟨i,hi⟩

theorem affine_cap (e : Fin q ≃ F) (p : F →+ Y) (sur : Function.Surjective p)
    (hk : 2 ≤ Fintype.card Y) (ans : F × F → Y) :
    (prune ((seeds e).map (fun i => (affine p i,ans i))) univ).card < (Fintype.card Y)^2 := by
  apply prune_card
  intro T large
  obtain ⟨i,h⟩ := affine_spread p sur hk T large
  exact ⟨_,List.mem_map.mpr ⟨i,all_seeds e i,rfl⟩,h⟩
theorem affine_cover (e : Fin q ≃ F) (p : F →+ Y) (sur : Function.Surjective p)
    (hk : 2 ≤ Fintype.card Y) (ans : F × F → Y) (z : F)
    (correct : ∀ i, affine p i z ≠ ans i) :
    let rs := (seeds e).map (fun i => (affine p i,ans i))
    z ∈ prune rs univ ∧ (prune rs univ).card < (Fintype.card Y)^2 := by
  intro rs
  constructor
  · apply (mem_prune _ _ _).mpr
    refine ⟨mem_univ _,?_⟩
    intro r hr
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    exact correct i
  · exact affine_cap e p sur hk ans

omit [Fintype F] [DecidableEq F] [DecidableEq Y] [Fintype Y] in
theorem hash_add (p : F →+ Y) (i : F × F) (x y : Fin d → F) :
    hashMap p i (fun j => x j + y j) = hashMap p i x + hashMap p i y := by
  simp [hashMap, add_mul, sum_add_distrib, mul_add]

omit [Fintype F] [DecidableEq F] [DecidableEq Y] [Fintype Y] in
theorem binary_add (p : F →+ Y) (i : F × F) (two : (1 : F) + 1 = 0)
    (x y : Fin d → Bool) :
    hashMap p i (fun j => if x j ^^ y j then 1 else 0) =
    hashMap p i (fun j => if x j then 1 else 0) +
    hashMap p i (fun j => if y j then 1 else 0) := by
  rw [← hash_add]
  congr 1
  funext j
  cases x j <;> cases y j <;> simp [two]

omit [Field F] [Fintype F] [DecidableEq F] in
theorem seed_bound (e : Fin q ≃ F) (K : ℕ) (upper : q ≤ 8*d*K^2) :
    (seeds e).length ≤ 64*d^2*K^4 := by
  rw [seed_count]
  exact (Nat.mul_le_mul upper upper).trans (le_of_eq (by ring))

end ProjectedCensusFV2Hash
#print axioms ProjectedCensusFV2Hash.missing
#print axioms ProjectedCensusFV2Hash.total
#print axioms ProjectedCensusFV2Hash.onto
#print axioms ProjectedCensusFV2Hash.uniform
#print axioms ProjectedCensusFV2Hash.scale
#print axioms ProjectedCensusFV2Hash.read_poly
#print axioms ProjectedCensusFV2Hash.bad
#print axioms ProjectedCensusFV2Hash.hash_eval
#print axioms ProjectedCensusFV2Hash.pairs
#print axioms ProjectedCensusFV2Hash.spread
#print axioms ProjectedCensusFV2Hash.faithful
#print axioms ProjectedCensusFV2Hash.all_seeds
#print axioms ProjectedCensusFV2Hash.seed_count
#print axioms ProjectedCensusFV2Hash.survivor_bound
#print axioms ProjectedCensusFV2Hash.singleton_survives
#print axioms ProjectedCensusFV2Hash.affine_spread
#print axioms ProjectedCensusFV2Hash.affine_cap
#print axioms ProjectedCensusFV2Hash.affine_cover
#print axioms ProjectedCensusFV2Hash.hash_add
#print axioms ProjectedCensusFV2Hash.binary_add
#print axioms ProjectedCensusFV2Hash.seed_bound
