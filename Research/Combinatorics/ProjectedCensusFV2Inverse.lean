module
public import Research.Combinatorics.ProjectedCensusFV2Gauss
public import Research.Combinatorics.ProjectedCensusFV2Original

/-! Compile a finite table of completed matrices into the decoder interface.
All label bits are constants. Free bits follow the (p-1)-bit table index. -/
@[expose] public section
namespace ProjectedCensusFV2Inverse
open Research.ProjectedCensus.BinaryLinear
open ProjectedCensusFV2Gauss
open ProjectedCensusFV8 ProjectedCensusFV8C ProjectedCensusFV8D
open ProjectedCensusFV8E ProjectedCensusFV8F ProjectedCensusFV8G
open ProjectedCensusFV2Bounded
variable {n : ℕ}

def vector (n : ℕ) (w : List Bool) : Vec n := fun i => readWire w i

def affine (p : ℕ) (label : List Bool) (a : ℕ → Bool) : ℕ → Row
  | 0 => zeroRow
  | j+1 =>
    let prev := affine p label a j
    if a j then
      if j < p then ⟨prev.constant != readWire label j,prev.wires⟩
      else ⟨prev.constant,(if p = 0 then j else j-1)::prev.wires⟩
    else prev

theorem affine_bound (p : ℕ) (label : List Bool) (a : ℕ → Bool) (k : ℕ) :

    let r := affine p label a k
    r.wires.length ≤ k ∧ ∀ j ∈ r.wires, j < k ∧ (0 < p → j+1 < k) := by
  induction k with
  | zero => simp [affine,zeroRow]
  | succ k ih =>
    rw [affine]
    dsimp only
    split
    · split
      · exact ⟨by dsimp; omega,fun j hj => by have := ih.2 j hj; omega⟩
      · simp only [List.length_cons,List.mem_cons]
        refine ⟨by omega,?_⟩
        rintro j (rfl|hj)
        · split <;> omega
        · have := ih.2 j hj; omega
    · exact ⟨by omega,fun j hj => by have := ih.2 j hj; omega⟩

theorem affine_eval (p : ℕ) (label : List Bool) (a x : ℕ → Bool) (u : List Bool) (k : ℕ)
    (h : ∀ i < k, x i = if i < p then readWire label i else readWire u (if p = 0 then i else i-1)) :
    rowValue (readWire u) (affine p label a k) = dot k a x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [dot,← ih (fun i hi => h i (by omega)),h k (by omega),affine]

    cases e : a k <;> by_cases b : k < p <;> simp [b,rowValue,parity] <;>
      cases hc : (affine p label a k).constant <;>
      cases hv : parity (readWire u) (affine p label a k).wires <;>
      simp

def forward (M : Mat n n) (p : ℕ) : List Row :=
  List.ofFn fun i : Fin p => affine 0 [] (extend (if h : i.val < n then M ⟨i,h⟩ else fun _ => false)) n


theorem forward_eval (M : Mat n n) (p : ℕ) (hp : p ≤ n) (w : List Bool) :
    (forward M p).map (rowValue (readWire w)) =
      List.ofFn (headVec p hp (matVec M (vector n w))) := by
  rw [forward,List.map_ofFn]
  congr 1
  funext i
  have lt : i.val < n := by omega
  simp only [Function.comp_apply,dite_eq_left lt,headVec,matVec]
  apply affine_eval
  intro j hj
  simp [extend,hj,vector]

theorem forward_bounds (M : Mat n n) (p : ℕ) :
    (forward M p).length = p ∧ ∀ r ∈ forward M p, ∀ i ∈ r.wires, i < n := by
  refine ⟨by simp [forward],?_⟩
  intro r hr i hi
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hr
  exact ((affine_bound 0 [] _ n).2 i hi).1

def backward (M : Mat n n) (p b : ℕ) : List Row :=
  if p = 0 then [] else
    List.ofFn fun i : Fin n =>
      affine p (word p b) (extend (inverseMatrix (gaussPlan M) i)) n

theorem backward_bounds (M : Mat n n) (p b : ℕ) (a : Entry) (h : a.rows = backward M p b)
    (j : ℕ) (hj : j < n) :
    (getRow a j).wires.length ≤ n ∧ ∀ l ∈ (getRow a j).wires, l < n-1 := by
  by_cases z : p = 0
  · simp [getRow,h,backward,z,zeroRow]
  simp only [getRow,h,backward,z,↓reduceIte,List.getElem?_ofFn,dite_eq_left hj,Option.getD_some]
  have hb := affine_bound p (word p b) (extend (inverseMatrix (gaussPlan M) ⟨j,hj⟩)) n
  exact ⟨hb.1,fun l hl => by have := (hb.2 l hl).2 (by omega); omega⟩

def input (p : ℕ) (code : List Bool) (y : Vec n) := code ++ (List.ofFn y).drop p

theorem input_read (p : ℕ) (hp : 0 < p) (code : List Bool) (hc : code.length = p-1)
    (y : Vec n) (j : ℕ) (hj : j < n) (le : p ≤ j) :
    readWire (input p code y) (j-1) = extend y j := by
  unfold input readWire
  rw [List.getElem?_append_right (by omega),List.getElem?_drop,
    show p+(j-1-code.length) = j by omega]
  simp [hj,extend]

theorem code_ok (code suffix : List Bool) : codeMatches (readWire (code++suffix)) 0 code = true := by
  suffices ∀ r : ℕ → Bool, ∀ k, (∀ j < code.length, r (k+j) = readWire code j) →
      codeMatches r k code = true by
    apply this
    intro j hj
    simp [readWire,List.getElem?_append_left hj]
  induction code with
  | nil => simp [codeMatches]
  | cons b bs ih =>
    intro r k h
    have e : r k = b := by simpa [readWire] using h 0 (by simp)
    simp only [codeMatches,e,beq_self_eq_true,Bool.true_and]
    apply ih
    intro j hj
    simpa [readWire,show k+(j+1) = k+1+j by omega] using h (j+1) (by simp [hj])


theorem backward_eval (M : Mat n n) (inj : Function.Injective (matVec M))
    (p : ℕ) (hp : 0 < p) (pn : p ≤ n) (w : List Bool) (hw : w.length = n)
    (a : Entry) (hc : a.code.length = p-1)
    (ha : a.rows = backward M p (projValue n (forward M p) (msbValue w))) :
    let u := input p a.code (matVec M (vector n w))
    (List.range n).map (fun j => rowValue (readWire u) (getRow a j)) = w := by
  let y := matVec M (vector n w)
  let u := input p a.code y
  let b := projValue n (forward M p) (msbValue w)
  have label : word p b = List.ofFn (headVec p pn y) := by
    have inv : word n (msbValue w) = w := by simpa [hw] using word_inverse w
    unfold b projValue
    rw [inv,forward_eval M p pn]
    simpa [y] using word_inverse (List.ofFn (headVec p pn y))
  have hx (i : ℕ) (hi : i < n) :
      extend y i = if i < p then readWire (word p b) i else readWire u (if p = 0 then i else i-1) := by
    split
    · next h => simp [label,readWire,h,headVec,extend,hi]
    · next h =>
      rw [ite_eq_right (by omega : p ≠ 0)]
      exact (input_read p hp _ hc y i hi (by omega)).symm
  apply List.ext_getElem (by simp [hw])
  intro j hj hj'
  have jn : j < n := by omega
  let i : Fin n := ⟨j,jn⟩
  have hg : getRow a j = affine p (word p b) (extend (inverseMatrix (gaussPlan M) i)) n := by
    simp only [getRow,ha,backward,show p ≠ 0 by omega,↓reduceIte,List.getElem?_ofFn,
      dite_eq_left jn,Option.getD_some]
    rfl
  rw [List.getElem_map,List.getElem_range,hg,affine_eval p _ _ (extend y) u n hx]
  have e := congrFun ((invert M inj).2.1 (vector n w)) i
  exact e.trans (by simp [vector,i,readWire,hj'])

theorem entry_rows (b start : ℕ) (rs : List (List Row)) (a : Entry)
    (h : a ∈ buildTable b start rs) : a.rows ∈ rs := by
  induction rs generalizing start with
  | nil => simp [buildTable] at h
  | cons r rs ih =>
    rw [buildTable,List.mem_cons] at h
    rcases h with rfl|ht
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih _ ht)

theorem entry_exists (b start : ℕ) (rs : List (List Row)) (r : List Row) (h : r ∈ rs) :
    ∃ a ∈ buildTable b start rs, a.rows = r ∧ a.code.length = b := by
  induction rs generalizing start with
  | nil => simp at h
  | cons t ts ih =>
    rw [buildTable]
    rcases List.mem_cons.mp h with rfl|ht
    · exact ⟨_,List.mem_cons_self,rfl,index_width _ _⟩
    · obtain ⟨a,ha,hr⟩ := ih (start+1) ht
      exact ⟨a,List.mem_cons_of_mem _ ha,hr⟩
/-- Only the raw linear maps are inputs. Completion and inversion are computed. -/
abbrev Raw := (n : ℕ) → List (ℕ → Vec n)

def matrices (R : Raw) (p n : ℕ) : List (Mat n n) :=
  if h : p ≤ n then (R n).map (fun r => complete r p h) else []

def family (R : Raw) (p n : ℕ) : List (List Row) :=
  (matrices R p n).map (fun M => forward M p)

def key (rs : List Row) := rs.map (fun r => (r.constant,r.wires))

theorem key_injective : Function.Injective key := by
  intro a b h
  induction a generalizing b with
  | nil => simpa [key] using h.symm
  | cons r rs ih =>
    cases b with
    | nil => simp [key] at h
    | cons t ts =>
      rcases r with ⟨u,v⟩
      rcases t with ⟨w,z⟩
      simp only [key,List.map_cons,List.cons.injEq,Prod.mk.injEq] at h
      rw [h.1.1,h.1.2,ih h.2]

def lookup (R : Raw) (p n : ℕ) (rs : List Row) : Mat n n :=
  ((matrices R p n).find? (fun M => decide (key (forward M p) = key rs))).getD (identity n)

theorem lookup_spec (R : Raw) (p n : ℕ) (rs : List Row) (hr : rs ∈ family R p n) :
    forward (lookup R p n rs) p = rs ∧ Function.Injective (matVec (lookup R p n rs)) := by
  obtain ⟨M,hM,rfl⟩ := List.mem_map.mp hr
  unfold lookup
  cases h : (matrices R p n).find? (fun N => decide (key (forward N p) = key (forward M p))) with
  | none => exact ((List.find?_eq_none.mp h M hM) (by simp)).elim
  | some N =>
    have eq := List.find?_some h
    have mem := List.mem_of_find?_eq_some h
    refine ⟨key_injective (of_decide_eq_true eq),?_⟩
    unfold matrices at mem
    split at mem
    · obtain ⟨r,_,rfl⟩ := List.mem_map.mp mem
      exact (completion r p _).1
    · simp at mem

def inverseRows (R : Raw) (p n : ℕ) (ps : List Pair) :=
  ps.map fun t => backward (lookup R p n t.1) p t.2

theorem rows_spec (R : Raw) (p n : ℕ) (ps : List Pair) (a : Entry)
    (ha : a ∈ buildTable (p-1) 0 (inverseRows R p n ps))
    (j : ℕ) (hj : j < n) :
    (getRow a j).wires.length ≤ n ∧ ∀ l ∈ (getRow a j).wires, l < n-1 := by
  obtain ⟨t,_,ht⟩ := List.mem_map.mp (entry_rows _ _ _ _ ha)
  exact backward_bounds _ _ _ a ht.symm j hj

def inverses (R : Raw) (p : ℕ) : InverseData p (family R p) where
  rows := inverseRows R p
  count := by simp [inverseRows]
  bounded := fun n ps _ a ha j hj => (rows_spec R p n ps a ha j hj).2
  support := fun n ps _ a ha j hj => (rows_spec R p n ps a ha j hj).1
  liftFiber := by
    intro n ps hp pn _ hall w hw rs hm
    let M := lookup R p n rs
    have ok := lookup_spec R p n rs (hall _ hm)
    let b := projValue n rs (msbValue w)
    have mem : backward M p b ∈ inverseRows R p n ps :=
      List.mem_map.mpr ⟨(rs,b),hm,rfl⟩
    obtain ⟨a,ha,hr,hc⟩ := entry_exists (p-1) 0 _ _ mem
    refine ⟨input p a.code (matVec M (vector n w)),?_,a,ha,code_ok _ _,?_⟩
    · simp [input,hc]; omega
    · apply backward_eval M ok.2 p hp pn.le w hw a hc
      rw [show forward M p = rs from ok.1]
      exact hr

theorem vector_list (x : Vec n) : vector n (List.ofFn x) = x := by
  funext j
  simp [vector,readWire]

def unpackWord (n t : ℕ) := vector n (word n t)

theorem pack_unpack (n t : ℕ) : List.ofFn (unpackWord n t) = word n t := by
  apply List.ext_getElem (by simp [word_length])
  intro i hi hj
  simp [unpackWord,vector,readWire,hj]

theorem word_count (n : ℕ) (S : Finset ℕ) (sub : S ⊆ Finset.range (2^n)) :
    (S.image (unpackWord n)).card = S.card := by
  apply Finset.card_image_of_injOn
  intro x hx y hy e
  have h := congrArg List.ofFn e
  rw [pack_unpack,pack_unpack] at h
  exact (word_value n x (Finset.mem_range.mp (sub hx))).symm.trans
    ((congrArg msbValue h).trans (word_value n y (Finset.mem_range.mp (sub hy))))

theorem projection_numeric (r : ℕ → Vec n) (p : ℕ) (hp : p ≤ n) (x : ℕ) :
    unpackWord p (projValue n (forward (complete r p hp) p) x) =
      project r p hp (unpackWord n x) := by
  unfold unpackWord projValue
  rw [forward_eval _ p hp]
  let y := project r p hp (vector n (word n x))
  have e : word p (msbValue (List.ofFn y)) = List.ofFn y := by
    simpa using word_inverse (List.ofFn y)
  change vector p (word p (msbValue (List.ofFn y))) = y
  rw [e,vector_list]

theorem numeric_refinement (r : ℕ → Vec n) (p : ℕ) (hp : p ≤ n) (S : Finset ℕ) :
    ((S.image (unpackWord n)).image (rawMap r p)).card ≤
    (S.image (projValue n (forward (complete r p hp) p))).card := by
  apply (refine_card r p hp _).trans
  rw [Finset.image_image,show project r p hp ∘ unpackWord n =
    unpackWord p ∘ projValue n (forward (complete r p hp) p) from
      funext fun x => (projection_numeric r p hp x).symm,← Finset.image_image]
  exact Finset.card_image_le

def Spread (R : Raw) (m p B D : ℕ) : Prop :=
  ∀ n ≤ m, p < n → ∀ S : Finset (Vec n), B ≤ S.card →
    ∃ r ∈ R n, D ≤ (S.image (rawMap r p)).card

def projections (R : Raw) (m p B D : ℕ) (hs : Spread R m p B D) :
    BoundedProjectionData m p B D :=
  boundedProjectionDataOf m p B D (family R p)
    (by
      intro n _ rows hr
      obtain ⟨M,_,rfl⟩ := List.mem_map.mp hr
      exact (forward_bounds M p).1)
    (by
      intro n _ rows hr
      obtain ⟨M,_,rfl⟩ := List.mem_map.mp hr
      exact (forward_bounds M p).2)
    (by
      intro n hm hn S sub large
      obtain ⟨r,hr,hcard⟩ := hs n hm hn (S.image (unpackWord n)) (by rwa [word_count n S sub])
      have mem : complete r p hn.le ∈ matrices R p n := by
        rw [matrices,dite_eq_left hn.le]
        exact List.mem_map.mpr ⟨r,hr,rfl⟩
      exact ⟨_,List.mem_map.mpr ⟨_,mem,rfl⟩,hcard.trans (numeric_refinement r p hn.le S)⟩)

open ProjectedCensusFV2Original ProjectedCensusFV2Masks

theorem raw_reconstruction (E : CircuitList) (he : Covers E) (s : List Bool) (p B D : ℕ)
    (R : Raw) (hs : Spread R (budget s) p B D)
    (hp : 0 < p) (hD : 0 < D) (hd : D ≤ 2^p) :
    let algorithm := reconstruct E s p B D (projections R (budget s) p B D hs) (inverses R p)
    (∀ w, algorithm = some w → ValidWitness s w ∧ w.length ≤ s.length) ∧
    (algorithm = none ↔ ¬ SAT s) :=
  reconstruction E he s p B D _ _ hp hD hd
def scale (m : ℕ) := 2^Nat.clog 2 m
def count (m : ℕ) := 16*(scale m)^2
def width (m : ℕ) := (4+Nat.clog 2 m*2)*4

theorem scale_bounds (m : ℕ) (hm : 1 < m) : m ≤ scale m ∧ scale m < 2*m := by
  refine ⟨Nat.le_pow_clog (by decide) m,?_⟩
  have h := Nat.pow_pred_clog_lt_self 2 hm
  rw [Nat.pred_eq_sub_one] at h
  have pos := Nat.clog_pos (by decide : 1 < 2) hm
  unfold scale
  rw [show Nat.clog 2 m = (Nat.clog 2 m-1)+1 by omega, pow_succ]
  omega

theorem alphabet (m : ℕ) : 2^width m = count m ^ 4 := by
  unfold width count scale
  rw [pow_mul,pow_add,pow_mul]
  rfl

theorem parameter_bounds (m : ℕ) (hm : 1 < m) :
    0 < width m ∧ 0 < scale m ^ 3 ∧ scale m ^ 3 ≤ 2^width m ∧
    count m ≤ qCap m ∧ 2^width m ≤ kCap m := by
  obtain ⟨lo,hi⟩ := scale_bounds m hm
  have pos : 0 < scale m := by omega
  have cq : count m ≤ qCap m := by
    calc
      _ ≤ 16*(2*(m+2))^2 := Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (by omega) _)
      _ = _ := by unfold qCap; ring
  rw [alphabet]
  refine ⟨by unfold width; omega,by positivity,?_,cq,Nat.pow_le_pow_left cq 4⟩
  calc
    _ ≤ scale m ^ 4 := Nat.pow_le_pow_right pos (by decide)
    _ ≤ _ := Nat.pow_le_pow_left (by
      unfold count
      have sq := Nat.pow_le_pow_right pos (show 1 ≤ 2 by decide)
      rw [pow_one] at sq
      omega) 4

theorem trace_bound (s : List Bool) (v : Verifier) (hv : checked s = some v)
    (hm : 1 < budget s) (E : CircuitList) (R : Raw)
    (hs : Spread R (budget s) (width (budget s)) (scale (budget s)^4) (scale (budget s)^3))
    (hc : ∀ n ≤ budget s, (R n).length ≤ count (budget s)) (j : ℕ) (hj : j ≤ budget s) :
    let m := budget s
    let P := projections R m (width m) (scale m^4) (scale m^3) hs
    let t := traceState (boundedStep (toCNF E) _ _ _ P (inverses R (width m))) v j
    t.n ≤ m ∧ t.gs.length ≤ gCap m := by
  have ok := checked_sound s v hv
  obtain ⟨_,_,_,cq,hk⟩ := parameter_bounds (budget s) hm
  apply bounded_trace_resource _ _ _ _ _ _ _ (ok.1.trans (by unfold budget; omega)) ok.2.1 _ hk j hj
  intro n hn
  change (family R (width (budget s)) n).length ≤ _
  unfold family matrices
  rw [List.length_map]
  split
  · rw [List.length_map]
    exact (hc n hn).trans cq
  · exact Nat.zero_le _

end ProjectedCensusFV2Inverse
#print axioms ProjectedCensusFV2Inverse.vector
#print axioms ProjectedCensusFV2Inverse.affine
#print axioms ProjectedCensusFV2Inverse.affine_bound
#print axioms ProjectedCensusFV2Inverse.affine_eval
#print axioms ProjectedCensusFV2Inverse.forward
#print axioms ProjectedCensusFV2Inverse.forward_eval
#print axioms ProjectedCensusFV2Inverse.forward_bounds
#print axioms ProjectedCensusFV2Inverse.backward
#print axioms ProjectedCensusFV2Inverse.backward_bounds
#print axioms ProjectedCensusFV2Inverse.input
#print axioms ProjectedCensusFV2Inverse.input_read
#print axioms ProjectedCensusFV2Inverse.code_ok
#print axioms ProjectedCensusFV2Inverse.backward_eval
#print axioms ProjectedCensusFV2Inverse.entry_rows
#print axioms ProjectedCensusFV2Inverse.entry_exists
#print axioms ProjectedCensusFV2Inverse.matrices
#print axioms ProjectedCensusFV2Inverse.family
#print axioms ProjectedCensusFV2Inverse.key
#print axioms ProjectedCensusFV2Inverse.key_injective
#print axioms ProjectedCensusFV2Inverse.lookup
#print axioms ProjectedCensusFV2Inverse.lookup_spec
#print axioms ProjectedCensusFV2Inverse.inverseRows
#print axioms ProjectedCensusFV2Inverse.rows_spec
#print axioms ProjectedCensusFV2Inverse.inverses
#print axioms ProjectedCensusFV2Inverse.vector_list
#print axioms ProjectedCensusFV2Inverse.unpackWord
#print axioms ProjectedCensusFV2Inverse.pack_unpack
#print axioms ProjectedCensusFV2Inverse.word_count
#print axioms ProjectedCensusFV2Inverse.projection_numeric
#print axioms ProjectedCensusFV2Inverse.numeric_refinement
#print axioms ProjectedCensusFV2Inverse.Spread
#print axioms ProjectedCensusFV2Inverse.projections
#print axioms ProjectedCensusFV2Inverse.raw_reconstruction
#print axioms ProjectedCensusFV2Inverse.scale
#print axioms ProjectedCensusFV2Inverse.count
#print axioms ProjectedCensusFV2Inverse.width
#print axioms ProjectedCensusFV2Inverse.scale_bounds
#print axioms ProjectedCensusFV2Inverse.alphabet
#print axioms ProjectedCensusFV2Inverse.parameter_bounds
#print axioms ProjectedCensusFV2Inverse.trace_bound
