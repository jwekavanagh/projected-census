module
public import Research.Combinatorics.ProjectedCensusFV2SideCNF

@[expose] public section
namespace ProjectedCensusFV2AppendixCNF
open ProjectedCensusFV8G ProjectedCensusFV2Original ProjectedCensusFV2Uniform
open ProjectedCensusFV2Exact ProjectedCensusFV2Masks ProjectedCensusFV2Comparator
open ProjectedCensusFV2Short ProjectedCensusFV2Tuple ProjectedCensusFV2Predicate
open ProjectedCensusFV2Appendix ProjectedCensusFV2Projection ProjectedCensusFV2Affine
open ProjectedCensusFV2SideCNF ProjectedCensusFV2Bridge

variable {t : ℕ}

def formula (s : Verifier) (ht : 0 < t) (a : Task t)
    (i : (field t ht).F × (field t ht).F) (j : Fin (t/8)) : Word :=
  match a with
  | .group G => encode s (select s.n G fun l =>
      bit (transform (field t ht) (Nat.div_le_self t 8) i (label t l) j))
  | .point hp d x => encodedHashQuery s (pointRow d hp x (Nat.div_le_self t 8) i j)

def fits (s : Verifier) (M : ℕ) : Task t → Prop
  | .group G => G.length ≤ M
  | .point _ d _ => d ≤ s.n

def sizeBound (s : Verifier) (M : ℕ) :=
  max (envelope s) (envelopeFor s (M*(4*s.n+2)+1))

theorem formula_spec (s : Verifier) (M : ℕ) (ht : 0 < t) (a : Task t)
    (ha : fits s M a) (i : (field t ht).F × (field t ht).F) (j : Fin (t/8)) :
    (formula s ht a i j).length ≤ sizeBound s M ∧
    ∀ z, Forced s a z → (SAT (formula s ht a i j) ↔
      bit (transform (field t ht) (Nat.div_le_self t 8) i z j) = true) := by
  cases a with
  | group G =>
    let f := fun z => bit (transform (field t ht) (Nat.div_le_self t 8) i z j)
    obtain ⟨bd,sz,_⟩ := select_spec s.n G (fun l => f (label t l))
    have le := sz.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (show G.length ≤ M from ha)) 1)
    exact ⟨le_max_of_le_right (encode_spec s _ bd _ le).1,fun z hz => group_sat s G z ht hz f⟩
  | point hp d x =>
    let D := field t ht
    let _ := D.field
    have hd : d ≤ s.n := ha
    have hm := mask_bound (fun l => bit (coordinateProjection D.coords
      (Nat.div_le_self t 8) (i.1*x^l) j)) d
    exact ⟨le_max_of_le_left (hash_query_size s (pointRow d hp x (Nat.div_le_self t 8) i j)
      (fun l hl => (hm.2 l hl).trans_le hd) (hm.1.trans hd)),point_sat s d hd ht x _ i j⟩

def answers (f : Verifier → Inputs → ℕ → Bool) : Answers :=
  fun s t ht a i => coordinates (t/8) (f s) (List.ofFn (formula s ht a i))

theorem covers_task (s : Verifier) (M : ℕ) (ht : 0 < t) (eight : 8 ∣ t)
    (f : Verifier → Inputs → ℕ → Bool)
    (ok : Excludes (fun i v => v i) (t/8) (sizeBound s M) (f s))
    (a : Task t) (ha : fits s M a) (z : Coordinates t) (hz : Forced s a z) :
    (oracle (answers f) s t a).length ≤ ProjectedCensusFV2Appendix.cap t ∧
      z ∈ oracle (answers f) s t a := by
  simp only [oracle,ht,↓reduceDIte]
  have hk : 0 < t/8 := by omega
  obtain ⟨len,inc⟩ := cover_spec (field t ht) (Nat.div_le_self t 8) hk (answers f s t ht a)
  constructor
  · rw [cap_spec]
    apply (Nat.pow_le_pow_left len.le 4).trans
    rw [← pow_mul,← pow_mul,show t/8*(2*4) = t by omega]
  · apply inc
    intro i eq
    let xs := List.ofFn (formula s ht a i)
    have hl : xs.length = t/8 := List.length_ofFn
    apply translate _ _ _ ok xs hl
    · intro x hx
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
      exact (formula_spec s M ht a ha i j).1
    · intro l h
      have lt := h.trans_eq hl
      change readBit l (answers f s t ht a i) = true ↔ SAT xs[l]
      rw [← eq]
      simp only [readBit,lt,↓reduceDIte,xs,List.getElem_ofFn]
      exact ((formula_spec s M ht a ha i ⟨l,lt⟩).2 z hz).symm

theorem group_correct (s : Verifier) (M : ℕ) (ht : 0 < t) (eight : 8 ∣ t)
    (f : Verifier → Inputs → ℕ → Bool)
    (ok : Excludes (fun i v => v i) (t/8) (sizeBound s M) (f s)) (small : (2^t)^2 < M) :
    Correct s.n t (acceptB s.n s.o s.gs) (short (oracle (answers f)) s t) := by
  intro G len i hi forced
  let z := fun j : Fin t => digit (i.testBit j.val)
  have h := covers_task s M ht eight f ok (.group G) (show G.length ≤ M by
    rw [len]; exact (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans small.le) z (by
    intro j v
    change (∃ w, w.length = s.n ∧ testSide _ G j.val v w = true) ↔ _
    rw [← testSide_spec,forced j.val j.isLt]
    simp only [z,show ∀ b, bit (digit b) = b by decide])
  rw [len] at hi
  refine ⟨?_,List.mem_map.mpr ⟨z,h.2,index_spec i hi⟩⟩
  rw [ProjectedCensusFV2Tuple.short,List.length_map]
  exact h.1.trans_lt ((Nat.sqrt_le_self _).trans_lt
    (Nat.sqrt_lt_self (one_lt_pow₀ (by decide) (by omega))))

theorem point_correct (s : Verifier) (M : ℕ) (ht : 0 < t) (eight : 8 ∣ t)
    (f : Verifier → Inputs → ℕ → Bool)
    (ok : Excludes (fun i v => v i) (t/8) (sizeBound s M) (f s)) (d : ℕ) (hd : d ≤ s.n) :
    ForcedReplies s d t ht (replies (oracle (answers f)) s d) := by
  let _ := (field t ht).field
  intro x y hy
  have h := covers_task s M ht eight f ok (.point ht d x) hd ((field t ht).coords y) (by
    intro i v
    rw [← hy i v]
    simp only [check,Bool.and_eq_true,acceptB_spec,beq_iff_eq,SideAt]
    exact ⟨fun ⟨w,_,hw,e⟩ => ⟨w,hw,e⟩,fun ⟨w,hw,e⟩ => ⟨w,hw.1,hw,e⟩⟩)
  exact ⟨by rw [replies,List.length_map]; exact h.1,
    List.mem_map.mpr ⟨_,h.2,(field t ht).coords.symm_apply_apply y⟩⟩


def algorithm (M : Verifier → ℕ) (c : ℕ) (f : Verifier → Inputs → ℕ → Bool) :=
  ProjectedCensusFV2Tuple.decoder M c (oracle (answers f))

def Result (E : CircuitList) (M : Verifier → ℕ) (c : ℕ) :=
  Covers E ∧ (∀ s d, (E s d).length ≤ bound (M s) c * limit (M s) c ∧
    ∀ w ∈ E s d, w.length = d) ∧
  ∀ x, (∀ w, search E x = some w → ValidWitness x w ∧ w.length ≤ x.length) ∧
    (search E x = none ↔ ¬ SAT x)

theorem reconstruction (M : Verifier → ℕ) (c : ℕ) (f : Verifier → Inputs → ℕ → Bool)
    (padding : ∀ s, (s.n+2)^20 ≤ M s)
    (ok : ∀ s, ∃ k, 0 < k ∧ 8*k ≤ bound (M s) c ∧
      Excludes (fun i v => v i) k (sizeBound s (M s)) (f s)) :
    Result (algorithm M c f) M c := by
  apply ProjectedCensusFV2Appendix.reconstruction M c _ _ padding
  intro s
  obtain ⟨k,hk,le,h⟩ := ok s
  have ht : 0 < 8*k := by omega
  have e : 8*k/8 = k := by omega
  have ex : Excludes (fun i v => v i) (8*k/8) (sizeBound s (M s)) (f s) := by rwa [e]
  exact ⟨_,ht,le,group_correct s _ ht (dvd_mul_right _ _) f ex,
    fun _ => point_correct s _ ht (dvd_mul_right _ _) f ex⟩

end ProjectedCensusFV2AppendixCNF

#print axioms ProjectedCensusFV2AppendixCNF.formula
#print axioms ProjectedCensusFV2AppendixCNF.fits
#print axioms ProjectedCensusFV2AppendixCNF.sizeBound
#print axioms ProjectedCensusFV2AppendixCNF.formula_spec
#print axioms ProjectedCensusFV2AppendixCNF.answers
#print axioms ProjectedCensusFV2AppendixCNF.covers_task
#print axioms ProjectedCensusFV2AppendixCNF.group_correct
#print axioms ProjectedCensusFV2AppendixCNF.point_correct
#print axioms ProjectedCensusFV2AppendixCNF.algorithm
#print axioms ProjectedCensusFV2AppendixCNF.Result
#print axioms ProjectedCensusFV2AppendixCNF.reconstruction
