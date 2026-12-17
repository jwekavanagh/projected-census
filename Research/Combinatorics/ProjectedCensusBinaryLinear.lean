module
public import Init

@[expose] public section
namespace Research.ProjectedCensus.BinaryLinear

abbrev Vec (n : Nat) := Fin n → Bool
abbrev Mat (r c : Nat) := Fin r → Fin c → Bool

/-- Extend a finite vector by zero. Dot products use an explicit finite loop. -/
def extend {n : Nat} (x : Vec n) (j : Nat) : Bool :=
  if h : j < n then x ⟨j,h⟩ else false

def dot : Nat → (Nat → Bool) → (Nat → Bool) → Bool
  | 0, _, _ => false
  | k+1, a, b => dot k a b != (a k && b k)

def matVec {r c : Nat} (M : Mat r c) (x : Vec c) : Vec r :=
  fun i => dot c (extend (M i)) (extend x)

def identity (n : Nat) : Mat n n := fun i j => decide (i = j)

theorem xor_step (a b c d e : Bool) :
    ((a != b) != ((c != d) && e)) = ((a != (c && e)) != (b != (d && e))) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl

theorem dot_xor_left (k : Nat) (a b x : Nat → Bool) :
    dot k (fun j => a j != b j) x = (dot k a x != dot k b x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [dot, ih]
    exact xor_step _ _ _ _ _

theorem extend_xor {n : Nat} (a b : Vec n) :
    extend (fun j => a j != b j) = fun j => extend a j != extend b j := by
  funext j
  by_cases h : j < n <;> simp [extend, h]

theorem dot_delta (k i : Nat) (x : Nat → Bool) :
    dot k (fun j => decide (i = j)) x = if i < k then x i else false := by
  induction k with
  | zero => simp [dot]
  | succ k ih =>
    rw [dot, ih]
    by_cases h : i < k
    · have hn : i ≠ k := by omega
      have hs : i < k+1 := by omega
      simp [h, hn, hs]
    · by_cases he : i = k
      · subst i; simp
      · have hs : ¬ i < k+1 := by omega
        simp [h, he, hs]

theorem extend_identity {n : Nat} (i : Fin n) :
    extend (identity n i) = fun j => decide (i.val = j) := by
  funext j
  by_cases h : j < n
  · by_cases he : i.val = j
    · have hf : i = (⟨j,h⟩ : Fin n) := Fin.ext he
      simp [extend, identity, h, hf]
    · have hf : i ≠ (⟨j,h⟩ : Fin n) := by
        intro e; exact he (congrArg Fin.val e)
      simp [extend, identity, h, he, hf]
  · have he : i.val ≠ j := by
      have hi := i.isLt
      omega
    simp [extend, h, he]

theorem matVec_identity {n : Nat} (x : Vec n) : matVec (identity n) x = x := by
  funext i
  simp only [matVec, extend_identity, dot_delta, i.isLt, if_true]
  simp [extend, i.isLt]

/-- Swapping two rows and adding a different row are involutions over F2.
A self-add is explicitly treated as the identity, not as row cancellation. -/
inductive RowOp (n : Nat) where
  | swap : Fin n → Fin n → RowOp n
  | add : Fin n → Fin n → RowOp n
  deriving Repr, DecidableEq

def act {n : Nat} (op : RowOp n) (x : Vec n) : Vec n :=
  match op with
  | .swap a b => fun i => if i = a then x b else if i = b then x a else x i
  | .add a b => fun i => if a = b then x i else if i = a then x a != x b else x i

theorem act_involutive {n : Nat} (op : RowOp n) (x : Vec n) :
    act op (act op x) = x := by
  funext i
  cases op with
  | swap a b =>
    by_cases hab : a = b
    · subst b; by_cases hi : i = a <;> simp [act, hi]
    · have hba : b ≠ a := Ne.symm hab
      by_cases hi : i = a
      · subst i; simp [act, hab, hba]
      · by_cases hj : i = b
        · subst i; simp [act, hab, hba]
        · simp [act, hi, hj]
  | add a b =>
    by_cases hab : a = b
    · simp [act, hab]
    · have hba : b ≠ a := Ne.symm hab
      by_cases hi : i = a
      · subst i
        simp only [act, hab, hba, if_false, if_true]
        cases x a <;> cases x b <;> rfl
      · simp [act, hab, hi]

def rowOp {r c : Nat} (op : RowOp r) (M : Mat r c) : Mat r c :=
  fun i j => act op (fun k => M k j) i

theorem rowOp_commutes {r c : Nat} (op : RowOp r) (M : Mat r c) (x : Vec c) :
    matVec (rowOp op M) x = act op (matVec M x) := by
  funext i
  simp only [matVec]
  cases op with
  | swap a b =>
    by_cases hi : i = a
    · subst i
      have hr : rowOp (.swap a b) M a = M b := by
        funext j
        simp [rowOp, act]
      rw [hr] <;> simp [act] <;> rfl
    · by_cases hj : i = b
      · subst i
        have hr : rowOp (.swap a b) M b = M a := by
          funext j
          simp [rowOp, act, hi]
        rw [hr] <;> simp [act, hi] <;> rfl
      · have hr : rowOp (.swap a b) M i = M i := by
          funext j
          simp [rowOp, act, hi, hj]
        rw [hr] <;> simp [act, hi, hj] <;> rfl
  | add a b =>
    by_cases hab : a = b
    · subst b
      have hr : rowOp (.add a a) M i = M i := by
        funext j
        simp [rowOp, act]
      rw [hr] <;> simp [act] <;> rfl
    · by_cases hi : i = a
      · subst i
        have hr : rowOp (.add a b) M a = (fun j => M a j != M b j) := by
          funext j
          simp [rowOp, act, hab]
        rw [hr, extend_xor, dot_xor_left] <;> simp [act, hab] <;> rfl
      · have hr : rowOp (.add a b) M i = M i := by
          funext j
          simp [rowOp, act, hab, hi]
        rw [hr] <;> simp [act, hab, hi] <;> rfl

def replay {n : Nat} : List (RowOp n) → Vec n → Vec n
  | [], x => x
  | op::ops, x => replay ops (act op x)

def undo {n : Nat} : List (RowOp n) → Vec n → Vec n
  | [], x => x
  | op::ops, x => act op (undo ops x)

theorem undo_replay {n : Nat} (ops : List (RowOp n)) (x : Vec n) :
    undo ops (replay ops x) = x := by
  induction ops generalizing x with
  | nil => rfl
  | cons op ops ih => simp only [replay, undo, ih, act_involutive]

theorem replay_undo {n : Nat} (ops : List (RowOp n)) (x : Vec n) :
    replay ops (undo ops x) = x := by
  induction ops generalizing x with
  | nil => rfl
  | cons op ops ih => simp only [replay, undo, act_involutive, ih]

def matrixReplay {r c : Nat} : List (RowOp r) → Mat r c → Mat r c
  | [], M => M
  | op::ops, M => matrixReplay ops (rowOp op M)

def matrixUndo {r c : Nat} : List (RowOp r) → Mat r c → Mat r c
  | [], M => M
  | op::ops, M => rowOp op (matrixUndo ops M)

theorem matrixReplay_commutes {r c : Nat} (ops : List (RowOp r)) (M : Mat r c) (x : Vec c) :
    matVec (matrixReplay ops M) x = replay ops (matVec M x) := by
  induction ops generalizing M with
  | nil => rfl
  | cons op ops ih => simp only [matrixReplay, replay, ih, rowOp_commutes]

theorem matrixUndo_commutes {r c : Nat} (ops : List (RowOp r)) (M : Mat r c) (x : Vec c) :
    matVec (matrixUndo ops M) x = undo ops (matVec M x) := by
  induction ops generalizing M with
  | nil => rfl
  | cons op ops ih => simp only [matrixUndo, undo, rowOp_commutes, ih]

/-- Explicit inverse candidate: replay the elimination operations on identity.
The row operations E satisfy E M = I when elimination succeeds. -/
def inverseMatrix {n : Nat} (ops : List (RowOp n)) : Mat n n :=
  matrixReplay ops (identity n)

theorem inverseMatrix_eval {n : Nat} (ops : List (RowOp n)) (x : Vec n) :
    matVec (inverseMatrix ops) x = replay ops x := by
  simp only [inverseMatrix, matrixReplay_commutes, matVec_identity]

theorem inverse_left {n : Nat} (M : Mat n n) (ops : List (RowOp n))
    (h : matrixReplay ops M = identity n) (x : Vec n) :
    matVec (inverseMatrix ops) (matVec M x) = x := by
  rw [inverseMatrix_eval, ← matrixReplay_commutes, h, matVec_identity]

theorem inverse_right {n : Nat} (M : Mat n n) (ops : List (RowOp n))
    (h : matrixReplay ops M = identity n) (y : Vec n) :
    matVec M (matVec (inverseMatrix ops) y) = y := by
  have hleft := inverse_left M ops h (matVec (inverseMatrix ops) y)
  simp only [inverseMatrix_eval] at hleft
  have he := congrArg (undo ops) hleft
  simpa only [inverseMatrix_eval, undo_replay] using he

/-- Gauss-Jordan: pivot in the unprocessed suffix, swap, then clear the
pivot column in all other rows. If no pivot exists, continue; the final
identity check prevents a singular matrix from yielding an inverse. -/
def pivotPlan {n : Nat} (M : Mat n n) (c : Fin n) : List (RowOp n) :=
  match (List.finRange n).find? (fun i => decide (c.val ≤ i.val) && M i c) with
  | none => []
  | some i =>
    let s := RowOp.swap c i
    let N := rowOp s M
    s :: ((List.finRange n).filter (fun j => (j != c) && N j c)).map (fun j => RowOp.add j c)

def plan {n : Nat} : List (Fin n) → Mat n n → List (RowOp n)
  | [], _ => []
  | c::cs, M =>
    let ops := pivotPlan M c
    ops ++ plan cs (matrixReplay ops M)

def gaussPlan {n : Nat} (M : Mat n n) : List (RowOp n) := plan (List.finRange n) M

theorem filter_length_le {α : Type} (p : α → Bool) (xs : List α) :
    (xs.filter p).length ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases h : p a <;> simp [List.filter, h] <;> omega

theorem pivotPlan_length {n : Nat} (M : Mat n n) (c : Fin n) :
    (pivotPlan M c).length ≤ n+1 := by
  cases h : (List.finRange n).find? (fun i => decide (c.val ≤ i.val) && M i c) with
  | none => simp [pivotPlan, h]
  | some i =>
    have hb := filter_length_le (fun j : Fin n => (j != c) && rowOp (RowOp.swap c i) M j c) (List.finRange n)
    simp only [pivotPlan, h, List.length_cons, List.length_map]
    simpa using Nat.succ_le_succ hb

theorem plan_length {n : Nat} (cs : List (Fin n)) (M : Mat n n) :
    (plan cs M).length ≤ cs.length * (n+1) := by
  induction cs generalizing M with
  | nil => simp [plan]
  | cons c cs ih =>
    have hp := pivotPlan_length M c
    have hr := ih (matrixReplay (pivotPlan M c) M)
    simp only [plan, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem gaussPlan_length {n : Nat} (M : Mat n n) :
    (gaussPlan M).length ≤ n*(n+1) := by
  simpa [gaussPlan] using plan_length (List.finRange n) M

/-- The certificate check inspects n² entries, never all 2^n vectors. -/
def checkIdentity {n : Nat} (M : Mat n n) : Bool :=
  (List.finRange n).all (fun i => (List.finRange n).all (fun j => decide (M i j = identity n i j)))

theorem all_member {α : Type} (f : α → Bool) (xs : List α)
    (h : xs.all f = true) (x : α) (hx : x ∈ xs) : f x = true := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    change (f a && xs.all f) = true at h
    have hs : f a = true ∧ xs.all f = true := by
      cases ha : f a <;> cases hb : xs.all f <;> simp_all
    rcases List.mem_cons.mp hx with he | hm
    · subst x; exact hs.1
    · exact ih hs.2 hm

theorem checkIdentity_sound {n : Nat} (M : Mat n n) (h : checkIdentity M = true) :
    M = identity n := by
  funext i j
  have hi : i ∈ List.finRange n := by simp
  have hj : j ∈ List.finRange n := by simp
  have hr := all_member (fun i => (List.finRange n).all (fun j => decide (M i j = identity n i j))) _ h i hi
  exact of_decide_eq_true (all_member (fun j => decide (M i j = identity n i j)) _ hr j hj)

def checkedPlan {n : Nat} (M : Mat n n) : Option (List (RowOp n)) :=
  let ops := gaussPlan M
  if checkIdentity (matrixReplay ops M) then some ops else none

theorem checkedPlan_sound {n : Nat} (M : Mat n n) (ops : List (RowOp n))
    (h : checkedPlan M = some ops) :
    matrixReplay ops M = identity n ∧ ops.length ≤ n*(n+1) := by
  by_cases hc : checkIdentity (matrixReplay (gaussPlan M) M) = true
  · have he : gaussPlan M = ops := by simpa [checkedPlan, hc] using h
    subst ops
    exact ⟨checkIdentity_sound _ hc, gaussPlan_length M⟩
  · simp [checkedPlan, hc] at h

theorem checkedPlan_coordinates {n : Nat} (M : Mat n n) (ops : List (RowOp n))
    (h : checkedPlan M = some ops) (w y : Vec n) :
    matVec (inverseMatrix ops) y = w ↔ matVec M w = y := by
  have hr := (checkedPlan_sound M ops h).1
  constructor
  · intro he
    rw [← he, inverse_right M ops hr]
  · intro he
    rw [← he, inverse_left M ops hr]

end Research.ProjectedCensus.BinaryLinear

#print axioms Research.ProjectedCensus.BinaryLinear.xor_step
#print axioms Research.ProjectedCensus.BinaryLinear.dot_xor_left
#print axioms Research.ProjectedCensus.BinaryLinear.extend_xor
#print axioms Research.ProjectedCensus.BinaryLinear.dot_delta
#print axioms Research.ProjectedCensus.BinaryLinear.extend_identity
#print axioms Research.ProjectedCensus.BinaryLinear.matVec_identity
#print axioms Research.ProjectedCensus.BinaryLinear.act_involutive
#print axioms Research.ProjectedCensus.BinaryLinear.rowOp_commutes
#print axioms Research.ProjectedCensus.BinaryLinear.undo_replay
#print axioms Research.ProjectedCensus.BinaryLinear.replay_undo
#print axioms Research.ProjectedCensus.BinaryLinear.matrixReplay_commutes
#print axioms Research.ProjectedCensus.BinaryLinear.matrixUndo_commutes
#print axioms Research.ProjectedCensus.BinaryLinear.inverseMatrix_eval
#print axioms Research.ProjectedCensus.BinaryLinear.inverse_left
#print axioms Research.ProjectedCensus.BinaryLinear.inverse_right
#print axioms Research.ProjectedCensus.BinaryLinear.filter_length_le
#print axioms Research.ProjectedCensus.BinaryLinear.pivotPlan_length
#print axioms Research.ProjectedCensus.BinaryLinear.plan_length
#print axioms Research.ProjectedCensus.BinaryLinear.gaussPlan_length
#print axioms Research.ProjectedCensus.BinaryLinear.all_member
#print axioms Research.ProjectedCensus.BinaryLinear.checkIdentity_sound
#print axioms Research.ProjectedCensus.BinaryLinear.checkedPlan_sound
#print axioms Research.ProjectedCensus.BinaryLinear.checkedPlan_coordinates
