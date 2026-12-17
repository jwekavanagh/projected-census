module
public import Research.Combinatorics.ProjectedCensusFV2Predicate

@[expose] public section
namespace ProjectedCensusFV2SideCNF
open ProjectedCensusFV8 ProjectedCensusFV8C ProjectedCensusFV8G
open ProjectedCensusFV2Exact ProjectedCensusFV2Masks ProjectedCensusFV2Comparator
open ProjectedCensusFV2Short ProjectedCensusFV2Tuple ProjectedCensusFV2Predicate
open ProjectedCensusFV2Appendix ProjectedCensusFV2Projection ProjectedCensusFV2Affine

variable {t k : ℕ}

def label (t i : ℕ) : Coordinates t := fun j => digit (i.testBit j.val)

theorem live_label (s : Verifier) (G : Group) (z : Coordinates t)
    (h : Forced s (.group G) z) (i : ℕ) (hi : i < G.length)
    (live : Live s.n (acceptB s.n s.o s.gs) G[i]) : label t i = z := by
  funext j
  have side : Side s.n (acceptB s.n s.o s.gs) G j.val (i.testBit j.val) := ⟨i,hi,live,rfl⟩
  rw [testSide_spec] at side
  have e := (h j _).mp side
  rw [label,← e]
  exact (show ∀ a : ZMod 2, digit (bit a) = a by decide) _

theorem group_sat (s : Verifier) (G : Group) (z : Coordinates t) (ht : 0 < t)
    (h : Forced s (.group G) z) (f : Coordinates t → Bool) :
    SAT (encode s (select s.n G (fun i => f (label t i)))) ↔ f z = true := by
  obtain ⟨bd,sz,ev⟩ := select_spec s.n G (fun i => f (label t i))
  rw [(encode_spec s _ bd _ sz).2]
  constructor
  · rintro ⟨w,hw,e⟩
    obtain ⟨i,hi,fi,hit⟩ := (ev w hw.1).mp e
    rwa [← live_label s G z h i hi ⟨w,hw.1,(acceptB_spec _ _ _ _).mpr hw,hit⟩]
  · intro hz
    have side : Side s.n (acceptB s.n s.o s.gs) G 0 (bit (z ⟨0,ht⟩)) :=
      (testSide_spec _ _ _ _ _).mpr ((h ⟨0,ht⟩ _).mpr rfl)
    obtain ⟨i,hi,live,_⟩ := side
    have eq := live_label s G z h i hi live
    obtain ⟨w,hw,ha,hit⟩ := live
    exact ⟨w,(acceptB_spec _ _ _ _).mp ha,(ev w hw).mpr ⟨i,hi,by rw [eq,hz],hit⟩⟩

theorem horner_sum {F : Type} [Field F] (x : F) (w : Word) (d : ℕ) :
    horner x (w.take d) = ∑ i ∈ Finset.range d, if readWire w i then x^i else 0 := by
  induction d generalizing w with
  | zero => simp [horner]
  | succ d ih =>
    cases w with
    | nil => simp [horner,readWire]
    | cons u w =>
      rw [List.take_succ_cons,horner,ih,Finset.sum_range_succ',Finset.mul_sum]
      simp [readWire,ProjectedCensusFV2RootSearch.digit,pow_succ']
      apply Finset.sum_congr rfl
      intro i _
      split <;> rename_i he <;> simp [he]

def pointRow (d : ℕ) (ht : 0 < t) (x : (field t ht).F) (le : k ≤ t)
    (i : (field t ht).F × (field t ht).F) (j : Fin k) : Row :=
  let D := field t ht
  let _ := D.field
  let p := coordinateProjection D.coords le
  ⟨bit (p i.2 j),mask (fun l => bit (p (i.1 * x^l) j)) d⟩

theorem point_eval (w : Word) (d : ℕ) (ht : 0 < t) (x : (field t ht).F) (le : k ≤ t)
    (i : (field t ht).F × (field t ht).F) (j : Fin k) :
    let D := field t ht
    let _ := D.field
    rowValue (readWire w) (pointRow d ht x le i j) =
      bit (transform D le i (D.coords (horner x (w.take d))) j) := by
  let D := field t ht
  let _ := D.field
  let p := coordinateProjection D.coords le
  let b := fun y => bit (p (i.1*y) j)
  have eq := parity_sum b (by simp [b,bit]) (by
    intro u v
    simp [b,mul_add,bit_sum]) x w d
  rw [← horner_sum] at eq
  change (bit (p i.2 j) != parity (readWire w) (mask (fun l => b (x^l)) d)) = bit (p (i.1 * D.coords.symm (D.coords _) + i.2) j)
  rw [eq,D.coords.symm_apply_apply,map_add,Pi.add_apply,bit_sum]
  exact (show ∀ a b : Bool, (a != b) = (b != a) by decide) _ _

theorem point_sat (s : Verifier) (d : ℕ) (hd : d ≤ s.n) (ht : 0 < t)
    (x : (field t ht).F) (le : k ≤ t) (i : (field t ht).F × (field t ht).F)
    (j : Fin k) (z : Coordinates t) (h : Forced s (.point ht d x) z) :
    SAT (encodedHashQuery s (pointRow d ht x le i j)) ↔
      bit (transform (field t ht) le i z j) = true := by
  let D := field t ht
  let _ := D.field
  have same (w : Word) (hw : Accept s.n s.o s.gs w) :
      D.coords (horner x (w.take d)) = z := by
    funext l
    apply (show ∀ a b : ZMod 2, bit a = bit b → a = b by decide)
    symm
    exact (h l _).mp ⟨w,hw.1,by simp [check,acceptB_spec,D]; exact hw⟩
  have hm := mask_bound (fun l => bit (coordinateProjection D.coords le (i.1*x^l) j)) d
  rw [query_sat _ _ (fun a ha => (hm.2 a ha).trans_le hd)]
  constructor
  · rintro ⟨w,hw,e⟩
    rw [point_eval,same w hw] at e
    exact e
  · intro eq
    obtain ⟨w,_,hw⟩ := (h ⟨0,ht⟩ _).mpr rfl
    have ha := (acceptB_spec _ _ _ _).mp (Bool.and_eq_true _ _ |>.mp hw).1
    exact ⟨w,ha,by rw [point_eval,same w ha]; exact eq⟩

end ProjectedCensusFV2SideCNF

#print axioms ProjectedCensusFV2SideCNF.label
#print axioms ProjectedCensusFV2SideCNF.live_label
#print axioms ProjectedCensusFV2SideCNF.group_sat
#print axioms ProjectedCensusFV2SideCNF.horner_sum
#print axioms ProjectedCensusFV2SideCNF.pointRow
#print axioms ProjectedCensusFV2SideCNF.point_eval
#print axioms ProjectedCensusFV2SideCNF.point_sat
