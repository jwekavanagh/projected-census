module
public import Research.Combinatorics.ProjectedCensusFV2Roots

@[expose] public section
namespace ProjectedCensusFV2RootTable
open Polynomial ProjectedCensusFV2Roots

variable {F : Type} [Field F]
abbrev Table (K : Type) := ℕ → ℕ → K

def Models (k b : ℕ) (A : Table F) (P : Bi F) : Prop :=
  P.natDegree ≤ k ∧ (∀ i, (P.coeff i).natDegree ≤ b) ∧
    ∀ i j, A i j = (P.coeff i).coeff j

def pack (k b : ℕ) (A : Table F) : Table F :=
  let v := Vector.ofFn fun i : Fin (k+1) => Vector.ofFn fun j : Fin (b+1) => A i j
  fun i j => if hi : i < k+1 then if hj : j < b+1 then v[i][j] else 0 else 0

variable {k b : ℕ} {A : Table F} {P : Bi F}

theorem packed (h : Models k b A P) : Models k b (pack k b A) P := by
  refine ⟨h.1,h.2.1,?_⟩
  intro i j
  by_cases hi : i ≤ k
  · by_cases hj : j ≤ b
    · simp [pack,hi,hj,h.2.2]
    · simp [pack,hi,hj,coeff_eq_zero_of_natDegree_lt ((h.2.1 i).trans_lt (Nat.lt_of_not_le hj))]
  · simp [pack,hi,coeff_eq_zero_of_natDegree_lt (h.1.trans_lt (Nat.lt_of_not_le hi))]

def translate (k : ℕ) (A : Table F) (c : F) : Table F :=
  fun i j => ∑ l ∈ Finset.range (k+1), A l j * (c^(l-i) * (l.choose i : F))

theorem translated (h : Models k b A P) (c : F) :
    Models k b (translate k A c) (taylor (C c) P) := by
  have eq (i j : ℕ) : translate k A c i j = ((taylor (C c) P).coeff i).coeff j := by
    conv => rhs; rw [P.as_sum_range' (k+1) (Nat.lt_succ_of_le h.1)]
    simp only [translate,h.2.2,map_sum,finsetSum_coeff,taylor_monomial,coeff_C_mul,
      coeff_X_add_C_pow,← map_pow,← map_natCast (C : F →+* F[X]),← map_mul,coeff_mul_C]
  refine ⟨by rw [natDegree_taylor]; exact h.1,?_,eq⟩
  intro i
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [← eq,translate]
  apply Finset.sum_eq_zero
  intro l _
  rw [h.2.2,coeff_eq_zero_of_natDegree_lt ((h.2.1 l).trans_lt hj),zero_mul]

def move (k : ℕ) (A : Table F) (c : F) : Table F :=
  fun i j => if i ≤ j then translate k A c i (j-i) else 0

theorem moved (h : Models k b A P) (c : F) :
    Models k (b+k) (move k A c) (shift P c) := by
  have t := translated h c
  refine ⟨?_,?_,?_⟩
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [shift_coeff,coeff_eq_zero_of_natDegree_lt (t.1.trans_lt hi),mul_zero]
  · intro i
    rw [shift_coeff]
    by_cases hi : i ≤ k
    · apply natDegree_mul_le.trans
      rw [natDegree_X_pow,Nat.add_comm]
      exact Nat.add_le_add (t.2.1 i) hi
    · rw [coeff_eq_zero_of_natDegree_lt (t.1.trans_lt (Nat.lt_of_not_le hi)),mul_zero,natDegree_zero]
      omega
  · intro i j
    rw [move,shift_coeff,coeff_X_pow_mul',t.2.2]

variable [DecidableEq F]

def columns (k b : ℕ) (A : Table F) :=
  (Finset.range (b+1)).filter fun j => ((Finset.range (k+1)).filter fun i => A i j ≠ 0).Nonempty

def orderX (k b : ℕ) (A : Table F) :=
  let s := columns k b A
  if h : s.Nonempty then s.min' h else 0

def reduce (k b : ℕ) (A : Table F) :=
  let n := orderX k b A
  pack k b (fun i j => A i (j+n))

theorem reduced (h : Models k b A P) {n : ℕ} {Q : Bi F}
    (eq : P = C (X^n) * Q) (hq : face Q ≠ 0) :
    orderX k b A = n ∧ Models k b (reduce k b A) Q := by
  have read (i j : ℕ) : A i (j+n) = (Q.coeff i).coeff j := by
    rw [h.2.2,eq,coeff_C_mul,coeff_X_pow_mul]
  have deg := h.1
  rw [eq,natDegree_C_mul (by simp)] at deg
  have low (j : ℕ) (hj : j ∈ columns k b A) : n ≤ j := by
    obtain ⟨_,i,hi'⟩ := Finset.mem_filter.mp hj
    have hi := (Finset.mem_filter.mp hi').2
    by_contra ne
    apply hi
    rw [h.2.2,eq,coeff_C_mul,coeff_X_pow_mul',ite_eq_right ne]
  have mem : n ∈ columns k b A := by
    have ex : ∃ i, (Q.coeff i).coeff 0 ≠ 0 := by
      by_contra! bad
      apply hq
      apply AddMonoidAlgebra.ext
      apply Finsupp.ext
      intro i
      rw [face,coeff_map,coeff_zero]
      exact bad i
    obtain ⟨i,hi⟩ := ex
    have hn : A i n ≠ 0 := by
      have e := read i 0
      rw [zero_add] at e
      exact e.symm ▸ hi
    have hi' : i ≤ k := by
      by_contra ne
      exact hi (by rw [coeff_eq_zero_of_natDegree_lt (deg.trans_lt (Nat.lt_of_not_le ne)),coeff_zero])
    have hb : n ≤ b := by
      by_contra ne
      exact hn (by rw [h.2.2,coeff_eq_zero_of_natDegree_lt ((h.2.1 i).trans_lt (Nat.lt_of_not_le ne))])
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hn⟩⟩
  have ord : orderX k b A = n := by
    have he : (columns k b A).Nonempty := ⟨n,mem⟩
    simp only [orderX,he,↓reduceDIte]
    exact le_antisymm (Finset.min'_le _ _ mem) (low _ (Finset.min'_mem _ he))
  refine ⟨ord,?_⟩
  simp only [reduce,ord]
  apply packed
  refine ⟨deg,?_,read⟩
  intro i
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [← read,h.2.2,coeff_eq_zero_of_natDegree_lt ((h.2.1 i).trans_lt (by omega : b < j+n))]

def child (k b : ℕ) (A : Table F) (c : F) :=
  reduce k (b+k) (pack k (b+k) (move k A c))

theorem child_spec (h : Models k b A P) (hp : face P ≠ 0) (c : F) :
    ∃ n Q, Child P c n Q ∧ face Q ≠ 0 ∧ Models k (b+k) (child k b A c) Q := by
  obtain ⟨n,Q,e,hq⟩ := child_exists P hp c
  have eq : shift P c = C (X^n) * Q := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro i
    rw [shift_coeff,coeff_C_mul,e i]
  exact ⟨n,Q,e,hq,(reduced (packed (moved h c)) eq hq).2⟩

end ProjectedCensusFV2RootTable

#print axioms ProjectedCensusFV2RootTable.Models
#print axioms ProjectedCensusFV2RootTable.pack
#print axioms ProjectedCensusFV2RootTable.packed
#print axioms ProjectedCensusFV2RootTable.translate
#print axioms ProjectedCensusFV2RootTable.translated
#print axioms ProjectedCensusFV2RootTable.move
#print axioms ProjectedCensusFV2RootTable.moved
#print axioms ProjectedCensusFV2RootTable.columns
#print axioms ProjectedCensusFV2RootTable.orderX
#print axioms ProjectedCensusFV2RootTable.reduce
#print axioms ProjectedCensusFV2RootTable.reduced
#print axioms ProjectedCensusFV2RootTable.child
#print axioms ProjectedCensusFV2RootTable.child_spec
