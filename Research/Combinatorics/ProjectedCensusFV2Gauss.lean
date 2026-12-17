module
public import Research.Combinatorics.ProjectedCensusBinaryLinear
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi

/-! Completeness of the existing deterministic Gauss–Jordan plan. -/
@[expose] public section
namespace ProjectedCensusFV2Gauss
open Research.ProjectedCensus.BinaryLinear
variable {n : ℕ}

def Fixed (M : Mat n n) (j : Fin n) : Prop := ∀ i, M i j = identity n i j

theorem dot_congr (k : ℕ) (a b x y : ℕ → Bool)
    (h : ∀ i < k, (a i && b i) = (x i && y i)) : dot k a b = dot k x y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [dot,dot,h k (by omega),ih (fun i hi => h i (by omega))]

theorem action_congr (M N : Mat n n) (x y : Vec n)
    (h : ∀ i j, (M i j && x j) = (N i j && y j)) : matVec M x = matVec N y := by
  funext i
  apply dot_congr
  intro j hj
  simpa [extend,hj] using h i ⟨j,hj⟩

theorem column (M : Mat n n) (c : Fin n) :
    matVec M (identity n c) = fun i => M i c := by
  funext i
  have h : matVec M (identity n c) i = matVec (identity n) (M i) c := by
    apply dot_congr
    intro j _
    exact Bool.and_comm _ _
  rw [h,matVec_identity]

theorem pivot_exists (M : Mat n n) (c : Fin n) (hinj : Function.Injective (matVec M))
    (fixed : ∀ j : Fin n, j < c → Fixed M j) :
    ∃ i : Fin n, c ≤ i ∧ M i c = true := by
  by_contra hn
  have hz (i : Fin n) (h : c ≤ i) : M i c = false := by
    cases e : M i c
    · rfl
    · exact (hn ⟨i,h,e⟩).elim
  let x := fun i => M i c
  have hx : matVec M x = matVec (identity n) x := by
    apply action_congr
    intro i j
    by_cases h : j < c
    · rw [fixed j h i]
    · simp [x,hz j (by omega)]
  rw [matVec_identity] at hx
  have h := congrFun (hinj (hx.trans (column M c).symm)) c
  simp [x,hz c le_rfl,identity] at h


theorem clear (c : Fin n) (xs : List (Fin n)) (nodup : xs.Nodup) (hc : c ∉ xs)
    (M : Mat n n) (i j : Fin n) :
    matrixReplay (xs.map (fun a => RowOp.add a c)) M i j =
      if i ∈ xs then M i j != M c j else M i j := by
  induction xs generalizing M with
  | nil => simp [matrixReplay]
  | cons a xs ih =>
    obtain ⟨ha,hn⟩ := List.nodup_cons.mp nodup
    simp only [List.mem_cons,not_or] at hc
    have ac := Ne.symm hc.1
    rw [List.map_cons,matrixReplay,ih hn hc.2]
    by_cases e : i = a
    · subst i
      simp [ha,rowOp,act,ac]
    · simp [rowOp,act,e,ac,hc.1]

theorem pivot_fixes (M : Mat n n) (c : Fin n) (hinj : Function.Injective (matVec M))
    (fixed : ∀ j : Fin n, j < c → Fixed M j) :
    ∀ j : Fin n, j ≤ c → Fixed (matrixReplay (pivotPlan M c) M) j := by
  intro j hj r
  unfold pivotPlan
  cases h : (List.finRange n).find? (fun i => decide (c.val ≤ i.val) && M i c) with
  | none =>
    obtain ⟨i,hi,hic⟩ := pivot_exists M c hinj fixed
    have bad := List.find?_eq_none.mp h i (List.mem_finRange i)
    simp [show c.val ≤ i.val from hi,hic] at bad
  | some i =>
    have find := List.find?_some h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at find
    have ci : c ≤ i := find.1
    let N := rowOp (.swap c i) M
    let xs := (List.finRange n).filter (fun a => (a != c) && N a c)
    have mem (a : Fin n) : a ∈ xs ↔ a ≠ c ∧ N a c = true := by simp [xs]
    have nd : xs.Nodup := List.Pairwise.filter _ (List.nodup_finRange n)
    have nc : c ∉ xs := by simp [mem]
    have one : N c c = true := by simp [N,rowOp,act,find.2]
    change matrixReplay (xs.map (fun a => RowOp.add a c)) N r j = _
    rw [clear c xs nd nc N r j]
    rcases lt_or_eq_of_le hj with lt | eq
    · have old : ∀ u, M u j = identity n u j := fixed j lt
      have keep (u : Fin n) : N u j = identity n u j := by
        have cj : c ≠ j := by omega
        have ij : i ≠ j := by omega
        by_cases e : u = c
        · subst u; simp [N,rowOp,act,old,identity,cj,ij]
        by_cases f : u = i
        · subst u; simp [N,rowOp,act,e,old,identity,cj,ij]
        · simp [N,rowOp,act,e,f,old]
      simp [keep,identity,show c ≠ j by omega]
    · subst j
      by_cases e : r = c
      · subst r; simp [nc,one,identity]
      · cases v : N r c <;> simp [mem,e,v,one,identity]


theorem replay_append (a b : List (RowOp n)) (M : Mat n n) :
    matrixReplay (a++b) M = matrixReplay b (matrixReplay a M) := by
  induction a generalizing M with
  | nil => rfl
  | cons x xs ih => exact ih (rowOp x M)

theorem replay_injective (ops : List (RowOp n)) (M : Mat n n)
    (hinj : Function.Injective (matVec M)) :
    Function.Injective (matVec (matrixReplay ops M)) := by
  intro x y h
  rw [matrixReplay_commutes,matrixReplay_commutes] at h
  apply hinj
  simpa only [undo_replay] using congrArg (undo ops) h

theorem finish (cs : List (Fin n)) (M : Mat n n) (hinj : Function.Injective (matVec M))
    (sorted : cs.Pairwise (· < ·))
    (past : ∀ j, j ∉ cs → Fixed M j ∧ ∀ i ∈ cs, j < i) :
    matrixReplay (plan cs M) M = identity n := by
  induction cs generalizing M with
  | nil =>
    funext i j
    exact (past j (by simp)).1 i
  | cons c cs ih =>
    obtain ⟨first,ord⟩ := List.pairwise_cons.mp sorted
    have fixed (j : Fin n) (hj : j < c) : Fixed M j := by
      apply (past j ?_).1
      intro hm
      rcases List.mem_cons.mp hm with rfl|h
      · omega
      · have := first j h; omega
    rw [plan,replay_append]
    apply ih _ (replay_injective _ M hinj) ord
    intro j hj
    have le : j ≤ c := by
      by_cases he : j = c
      · exact he.le
      · exact ((past j (by simp [he,hj])).2 c (by simp)).le
    exact ⟨pivot_fixes M c hinj fixed j le,fun i hi => lt_of_le_of_lt le (first i hi)⟩

theorem gauss_complete (M : Mat n n) (hinj : Function.Injective (matVec M)) :
    matrixReplay (gaussPlan M) M = identity n :=
  finish _ M hinj (List.pairwise_lt_finRange n) (fun j h => (h (List.mem_finRange j)).elim)

theorem checked_iff (M : Mat n n) :
    checkedPlan M = some (gaussPlan M) ↔ Function.Injective (matVec M) := by
  constructor
  · intro h x y he
    have hleft := inverse_left M _ (checkedPlan_sound M _ h).1
    exact (hleft x).symm.trans ((congrArg _ he).trans (hleft y))
  · intro h
    simp [checkedPlan,gauss_complete M h,checkIdentity]

theorem invert (M : Mat n n) (hinj : Function.Injective (matVec M)) :
    let ops := gaussPlan M
    ops.length ≤ n*(n+1) ∧
    Function.LeftInverse (matVec (inverseMatrix ops)) (matVec M) ∧
    Function.RightInverse (matVec (inverseMatrix ops)) (matVec M) :=
  ⟨gaussPlan_length M,inverse_left M _ (gauss_complete M hinj),
    inverse_right M _ (gauss_complete M hinj)⟩
def plus (x y : Vec n) : Vec n := fun j => x j != y j
def form (a x : Vec n) := dot n (extend a) (extend x)

theorem dot_symm (k : ℕ) (x y : ℕ → Bool) : dot k x y = dot k y x := by
  apply dot_congr
  intro j _
  exact Bool.and_comm _ _

theorem form_add (a x y : Vec n) : form a (plus x y) = (form a x != form a y) := by
  unfold form plus
  rw [extend_xor,dot_symm,dot_xor_left,dot_symm _ (extend x),dot_symm _ (extend y)]

theorem mat_add (M : Mat n n) (x y : Vec n) :
    matVec M (plus x y) = plus (matVec M x) (matVec M y) :=
  funext fun i => form_add (M i) x y

def Agree (j : ℕ) (x y : Vec n) := ∀ i : Fin n, i.val < j → x i = y i

theorem determined (f : Vec n → Bool)
    (add : ∀ x y, f (plus x y) = (f x != f y))
    (j : ℕ) (zero : ∀ i : Fin n, j ≤ i.val → f (identity n i) = false)
    (x y : Vec n) (agree : Agree j x y) : f x = f y := by
  suffices ∀ k, k ≤ n → ∀ z : Vec n,
      (∀ i : Fin n, i.val < j ∨ k ≤ i.val → z i = y i) → f z = f y by
    exact this n le_rfl x (fun i h => agree i (by omega))
  intro k
  induction k with
  | zero =>
    intro _ z h
    exact congrArg f (funext fun i => h i (by omega))
  | succ k ih =>
    intro hk z h
    let i : Fin n := ⟨k,hk⟩
    by_cases eq : z i = y i
    · apply ih (by omega)
      intro u hu
      by_cases e : u = i
      · exact e.symm ▸ eq
      · apply h
        have uk : u.val ≠ k := fun t => e (Fin.ext t)
        omega
    have le : j ≤ i.val := by
      by_contra hj
      exact eq (h i (.inl (by omega)))
    have same : f (plus z (identity n i)) = f z := by rw [add,zero i le]; simp
    rw [← same]
    apply ih (by omega)
    intro u hu
    by_cases e : u = i
    · subst u
      cases a : z i <;> cases b : y i <;> simp_all [plus,identity]
    · have v := h u (by have uk : u.val ≠ k := fun t => e (Fin.ext t); omega)
      simp [plus,identity,Ne.symm e,v]

def response (M : Mat n n) (a : Vec n) (x : Vec n) : Bool :=
  form a (matVec (inverseMatrix (gaussPlan M)) x)

theorem response_add (M : Mat n n) (a x y : Vec n) :
    response M a (plus x y) = (response M a x != response M a y) := by
  simp only [response,mat_add,form_add]

theorem response_apply (M : Mat n n) (hinj : Function.Injective (matVec M)) (a x : Vec n) :
    response M a (matVec M x) = form a x := by
  unfold response
  rw [(invert M hinj).2.1 x]

def replaceRow (M : Mat n n) (a : Vec n) (u : Fin n) : Mat n n :=
  fun i => if i = u then a else M i

theorem replace_injective (M : Mat n n) (hinj : Function.Injective (matVec M))
    (a : Vec n) (u : Fin n) (hit : response M a (identity n u) = true) :
    Function.Injective (matVec (replaceRow M a u)) := by
  intro x y eq
  have same (i : Fin n) (ne : i ≠ u) : matVec M x i = matVec M y i := by
    simpa [matVec,replaceRow,ne] using congrFun eq i
  have h : form a x = form a y := by simpa [form,matVec,replaceRow] using congrFun eq u
  apply hinj
  funext i
  by_cases ne : i = u
  · subst i
    by_contra diff
    have e : plus (matVec M x) (matVec M y) = identity n u := by
      funext i
      by_cases iu : i = u
      · subst i
        simp [plus,identity,diff]
      · simp [plus,identity,same i iu,Ne.symm iu]
    rw [← e,response_add,response_apply M hinj,response_apply M hinj,h] at hit
    simp at hit
  · exact same i ne

def choose (M : Mat n n) (a : Vec n) (j : Fin n) :=
  (List.finRange n).find? (fun u => decide (j ≤ u) && response M a (identity n u))

def insertRow (M : Mat n n) (a : Vec n) (j : Fin n) : Mat n n :=
  match choose M a j with
  | none => M
  | some u => rowOp (.swap j u) (replaceRow M a u)

theorem insert_spec (M : Mat n n) (hinj : Function.Injective (matVec M))
    (a : Vec n) (j : Fin n) :
    let N := insertRow M a j
    Function.Injective (matVec N) ∧
    ∀ x y, Agree (j.val+1) (matVec N x) (matVec N y) →
      Agree j.val (matVec M x) (matVec M y) ∧ form a x = form a y := by
  unfold insertRow
  cases h : choose M a j with
  | none =>
    refine ⟨hinj,fun x y eq => ⟨fun i hi => eq i (by omega),?_⟩⟩
    have zero (i : Fin n) (hi : j.val ≤ i.val) : response M a (identity n i) = false := by
      have miss := List.find?_eq_none.mp h i (List.mem_finRange i)
      simpa [show j ≤ i from hi] using miss
    rw [← response_apply M hinj a x,← response_apply M hinj a y]
    exact determined _ (response_add M a) j.val zero _ _ (fun i hi => eq i (by omega))
  | some u =>
    unfold choose at h
    have ok := List.find?_some h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    have ju := ok.1
    have inj := replace_injective M hinj a u ok.2
    refine ⟨replay_injective [.swap j u] _ inj,fun x y eq => ⟨?_,?_⟩⟩
    · intro i hi
      have ij : i ≠ j := by omega
      have iu : i ≠ u := by omega
      have row : rowOp (.swap j u) (replaceRow M a u) i = M i := by
        funext l
        simp [rowOp,act,replaceRow,ij,iu]
      have z := eq i (by omega)
      simp only [matVec,row] at z
      exact z
    · have row : rowOp (.swap j u) (replaceRow M a u) j = a := by
        funext l
        simp [rowOp,act,replaceRow]
      have z := eq j (by omega)
      simp only [matVec,row] at z
      exact z

def complete (raw : ℕ → Vec n) : (k : ℕ) → k ≤ n → Mat n n
  | 0, _ => identity n
  | k+1, h => insertRow (complete raw k (by omega)) (raw k) ⟨k,h⟩

theorem completion (raw : ℕ → Vec n) (p : ℕ) (hp : p ≤ n) :
    let M := complete raw p hp
    Function.Injective (matVec M) ∧
    ∀ x y, Agree p (matVec M x) (matVec M y) → ∀ j < p, form (raw j) x = form (raw j) y := by
  induction p with
  | zero =>
    refine ⟨fun x y h => ?_,fun _ _ _ j hj => by omega⟩
    simpa [complete,matVec_identity] using h
  | succ k ih =>
    obtain ⟨inj,refineOld⟩ := ih (by omega)
    have step := insert_spec _ inj (raw k) ⟨k,hp⟩
    refine ⟨step.1,fun x y h j hj => ?_⟩
    obtain ⟨prev,last⟩ := step.2 x y h
    by_cases e : j = k
    · subst j; exact last
    · exact refineOld x y prev j (by omega)

def headVec (p : ℕ) (hp : p ≤ n) (x : Vec n) : Vec p :=
  fun j => x (Fin.castLE hp j)

def tailVec (p : ℕ) (x : Vec n) : Vec (n-p) :=
  fun j => x ⟨p+j.val,by omega⟩

def joinVec (p : ℕ) (b : Vec p) (z : Vec (n-p)) : Vec n :=
  fun i => if h : i.val < p then b ⟨i,h⟩ else z ⟨i.val-p,by omega⟩

theorem join_parts (p : ℕ) (hp : p ≤ n) (x : Vec n) :
    joinVec p (headVec p hp x) (tailVec p x) = x := by
  funext i
  unfold joinVec
  split
  · rfl
  · unfold tailVec
    exact congrArg x (Fin.ext (by simp; omega))

theorem parts_join (p : ℕ) (hp : p ≤ n) (b : Vec p) (z : Vec (n-p)) :
    headVec p hp (joinVec p b z) = b ∧ tailVec p (joinVec (n := n) p b z) = z := by
  constructor
  · funext i
    simp [headVec,joinVec]
  · funext i
    simp [tailVec,joinVec]

def project (raw : ℕ → Vec n) (p : ℕ) (hp : p ≤ n) (x : Vec n) : Vec p :=
  headVec p hp (matVec (complete raw p hp) x)

def liftLabel (raw : ℕ → Vec n) (p : ℕ) (hp : p ≤ n) (b : Vec p) (z : Vec (n-p)) :=
  matVec (inverseMatrix (gaussPlan (complete raw p hp))) (joinVec p b z)

theorem fiber (raw : ℕ → Vec n) (p : ℕ) (hp : p ≤ n) (b : Vec p) :
    Function.Injective (liftLabel raw p hp b) ∧
    ∀ x, project raw p hp x = b ↔ ∃ z, liftLabel raw p hp b z = x := by
  let M := complete raw p hp
  obtain ⟨_,left,right⟩ := invert M (completion raw p hp).1
  have inv (z : Vec (n-p)) : matVec M (liftLabel raw p hp b z) = joinVec p b z :=
    right _
  constructor
  · intro x y eq
    have e := congrArg (matVec M) eq
    rw [inv,inv] at e
    have v := congrArg (tailVec p) e
    rwa [(parts_join p hp b x).2,(parts_join p hp b y).2] at v
  · intro x
    constructor
    · intro hx
      subst b
      refine ⟨tailVec p (matVec M x),?_⟩
      unfold liftLabel project
      rw [show M = complete raw p hp from rfl,join_parts]
      exact left x
    · rintro ⟨z,rfl⟩
      exact (congrArg (headVec p hp) (inv z)).trans (parts_join p hp b z).1

def rawMap (raw : ℕ → Vec n) (p : ℕ) (x : Vec n) : Vec p :=
  fun i => form (raw i.val) x

theorem refine_card (raw : ℕ → Vec n) (p : ℕ) (hp : p ≤ n) (S : Finset (Vec n)) :
    (S.image (rawMap raw p)).card ≤ (S.image (project raw p hp)).card := by
  let recover := fun b => rawMap raw p (liftLabel raw p hp b (fun _ => false))
  have eq (x : Vec n) : rawMap raw p x = recover (project raw p hp x) := by
    let y := liftLabel raw p hp (project raw p hp x) (fun _ => false)
    have e : project raw p hp y = project raw p hp x :=
      ((fiber raw p hp _).2 y).mpr ⟨_,rfl⟩
    have h : Agree p (matVec (complete raw p hp) x) (matVec (complete raw p hp) y) :=
      fun i hi => congrFun e.symm ⟨i.val,hi⟩
    funext i
    exact (completion raw p hp).2 x y h i.val i.isLt
  rw [show rawMap raw p = recover ∘ project raw p hp from funext eq,← Finset.image_image]
  exact Finset.card_image_le

theorem onto_label (raw : ℕ → Vec n) (p : ℕ) (hp : p ≤ n) :
    Function.Surjective (project raw p hp) := by
  intro b
  exact ⟨_,((fiber raw p hp b).2 _).mpr ⟨fun _ => false,rfl⟩⟩

end ProjectedCensusFV2Gauss
#print axioms ProjectedCensusFV2Gauss.dot_congr
#print axioms ProjectedCensusFV2Gauss.action_congr
#print axioms ProjectedCensusFV2Gauss.column
#print axioms ProjectedCensusFV2Gauss.pivot_exists
#print axioms ProjectedCensusFV2Gauss.clear
#print axioms ProjectedCensusFV2Gauss.pivot_fixes
#print axioms ProjectedCensusFV2Gauss.replay_append
#print axioms ProjectedCensusFV2Gauss.replay_injective
#print axioms ProjectedCensusFV2Gauss.finish
#print axioms ProjectedCensusFV2Gauss.gauss_complete
#print axioms ProjectedCensusFV2Gauss.checked_iff
#print axioms ProjectedCensusFV2Gauss.invert
#print axioms ProjectedCensusFV2Gauss.dot_symm
#print axioms ProjectedCensusFV2Gauss.form_add
#print axioms ProjectedCensusFV2Gauss.mat_add
#print axioms ProjectedCensusFV2Gauss.determined
#print axioms ProjectedCensusFV2Gauss.response_add
#print axioms ProjectedCensusFV2Gauss.response_apply
#print axioms ProjectedCensusFV2Gauss.replace_injective
#print axioms ProjectedCensusFV2Gauss.insert_spec
#print axioms ProjectedCensusFV2Gauss.completion
#print axioms ProjectedCensusFV2Gauss.join_parts
#print axioms ProjectedCensusFV2Gauss.parts_join
#print axioms ProjectedCensusFV2Gauss.fiber
#print axioms ProjectedCensusFV2Gauss.refine_card
#print axioms ProjectedCensusFV2Gauss.onto_label
