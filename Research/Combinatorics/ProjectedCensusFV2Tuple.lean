module
public import Research.Combinatorics.ProjectedCensusFV2Appendix

@[expose] public section
namespace ProjectedCensusFV2Tuple
open ProjectedCensusFV2Short ProjectedCensusFV2Appendix ProjectedCensusFV2Exact
open ProjectedCensusFV2Projection ProjectedCensusFV8G ProjectedCensusFV2Original
open ProjectedCensusFV2Masks ProjectedCensusFV2Uniform

inductive Task (t : ℕ) where
  | group (G : Group)
  | point (ht : 0 < t) (d : ℕ) (x : (field t ht).F)

variable {t : ℕ}

def check (s : Verifier) (a : Task t) (i : Fin t) (v : Bool) (w : Word) : Bool :=
  match a with
  | .group G => testSide (acceptB s.n s.o s.gs) G i.val v w
  | .point ht d x =>
    let D := field t ht
    let _ := D.field
    acceptB s.n s.o s.gs w && (bit (D.coords (horner x (w.take d)) i) == v)

def Forced (s : Verifier) (a : Task t) (z : Coordinates t) :=
  ∀ i v, (∃ w, w.length = s.n ∧ check s a i v w = true) ↔ bit (z i) = v

abbrev Oracle := (s : Verifier) → (t : ℕ) → Task t → List (Coordinates t)

def Valid (O : Oracle) (s : Verifier) (t : ℕ) :=
  ∀ (a : Task t), (match a with | .group G => G.length = 2^t | .point _ d _ => d ≤ s.n) →
    ∀ z, Forced s a z → (O s t a).length ≤ ProjectedCensusFV2Appendix.cap t ∧ z ∈ O s t a

def index (z : Coordinates t) :=
  (BitVec.ofBoolListLE (List.ofFn fun i => bit (z i))).toNat

theorem index_spec (i : ℕ) (hi : i < 2^t) :
    index (fun j : Fin t => digit (i.testBit j.val)) = i := by
  let L := List.ofFn fun j : Fin t => bit (digit (i.testBit j.val))
  have len : L.length = t := List.length_ofFn
  have eq : BitVec.ofBoolListLE L = BitVec.ofNatLT i (by rw [len]; exact hi) := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [BitVec.getLsbD_ofBoolListLE,BitVec.getLsbD_ofNatLT,List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hj,Option.getD_some]
    simp only [L,List.getElem_ofFn]
    exact (show ∀ b, bit (digit b) = b by decide) _
  exact congrArg BitVec.toNat eq

def short (O : Oracle) (s : Verifier) (t : ℕ) : Cover :=
  fun G => (O s t (.group G)).map index

theorem short_spec (O : Oracle) (s : Verifier) (ht : 0 < t) (ok : Valid O s t) :
    Correct s.n t (acceptB s.n s.o s.gs) (short O s t) := by
  intro G len i hi forced
  let z := fun j : Fin t => digit (i.testBit j.val)
  have h := ok (.group G) len z (by
    intro j v
    change (∃ w, w.length = s.n ∧ testSide _ G j.val v w = true) ↔ _
    rw [← testSide_spec,forced j.val j.isLt]
    simp only [z,show ∀ b, bit (digit b) = b by decide])
  rw [len] at hi
  refine ⟨?_,List.mem_map.mpr ⟨z,h.2,index_spec i hi⟩⟩
  rw [short,List.length_map]
  exact h.1.trans_lt ((Nat.sqrt_le_self _).trans_lt
    (Nat.sqrt_lt_self (one_lt_pow₀ (by decide) (by omega))))

def replies (O : Oracle) (s : Verifier) (d : ℕ) : Replies :=
  fun t ht x => let _ := (field t ht).field; (O s t (.point ht d x)).map (field t ht).coords.symm

theorem point_spec (O : Oracle) (s : Verifier) (ht : 0 < t) (ok : Valid O s t) (d : ℕ) (hd : d ≤ s.n) :
    ForcedReplies s d t ht (replies O s d) := by
  let _ := (field t ht).field
  intro x y hy
  have h := ok (.point ht d x) hd ((field t ht).coords y) (by
    intro i v
    rw [← hy i v]
    simp only [check,Bool.and_eq_true,acceptB_spec,beq_iff_eq,SideAt]
    exact ⟨fun ⟨w,_,hw,e⟩ => ⟨w,hw,e⟩,fun ⟨w,hw,e⟩ => ⟨w,hw.1,hw,e⟩⟩)
  exact ⟨by rw [replies,List.length_map]; exact h.1,
    List.mem_map.mpr ⟨_,h.2,(field t ht).coords.symm_apply_apply y⟩⟩

def decoder (M : Verifier → ℕ) (c : ℕ) (O : Oracle) :=
  ProjectedCensusFV2Appendix.enumerate M c (short O) (replies O)

theorem reconstruction (M : Verifier → ℕ) (c : ℕ) (O : Oracle)
    (padding : ∀ s, (s.n+2)^20 ≤ M s)
    (ok : ∀ s, ∃ t, 0 < t ∧ t ≤ bound (M s) c ∧ Valid O s t) :
    let E := decoder M c O
    Covers E ∧ (∀ s d, (E s d).length ≤ bound (M s) c * limit (M s) c ∧
      ∀ w ∈ E s d, w.length = d) ∧
    ∀ x, (∀ w, search E x = some w → ValidWitness x w ∧ w.length ≤ x.length) ∧
      (search E x = none ↔ ¬ SAT x) := by
  apply ProjectedCensusFV2Appendix.reconstruction M c (short O) (replies O) padding
  intro s
  obtain ⟨t,ht,le,h⟩ := ok s
  exact ⟨t,ht,le,fun _ => short_spec O s ht h,fun _ => point_spec O s ht h⟩

end ProjectedCensusFV2Tuple

#print axioms ProjectedCensusFV2Tuple.check
#print axioms ProjectedCensusFV2Tuple.Forced
#print axioms ProjectedCensusFV2Tuple.Valid
#print axioms ProjectedCensusFV2Tuple.index
#print axioms ProjectedCensusFV2Tuple.index_spec
#print axioms ProjectedCensusFV2Tuple.short
#print axioms ProjectedCensusFV2Tuple.short_spec
#print axioms ProjectedCensusFV2Tuple.replies
#print axioms ProjectedCensusFV2Tuple.point_spec
#print axioms ProjectedCensusFV2Tuple.decoder
#print axioms ProjectedCensusFV2Tuple.reconstruction
