module
public import Research.Combinatorics.ProjectedCensusFV2G
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.List.OfFn

/-! Section 6. Enumerate score cutoffs directly. The unknown language
occurs only in proofs, never in the computation of the excluded vector. -/
@[expose] public section
namespace ProjectedCensusFV2Selector
open Finset ProjectedCensusFV2G
variable {A X : Type} [LinearOrder A]

def beats (sel : A → A → A) (x y : A) : Bool :=
  decide (x ≠ y ∧ sel (min x y) (max x y) = x)

def Selects (P : A → Prop) (sel : A → A → A) : Prop :=
  ∀ x y, (sel x y = x ∨ sel x y = y) ∧ (P x ∨ P y → P (sel x y))

theorem cross {P : A → Prop} {sel : A → A → A} (good : Selects P sel)
    (x y : A) (hx : P x) (hy : ¬ P y) :
    beats sel x y = true ∧ beats sel y x = false := by
  have ne : x ≠ y := by rintro rfl; contradiction
  have h : sel (min x y) (max x y) = x := by
    rcases le_total x y with l | l
    · rw [min_eq_left l, max_eq_right l]
      exact (good x y).1.resolve_right (fun e => hy (e ▸ (good x y).2 (.inl hx)))
    · rw [min_eq_right l, max_eq_left l]
      exact (good y x).1.resolve_left (fun e => hy (e ▸ (good y x).2 (.inr hx)))
  simp [beats, min_comm y x, max_comm y x, h, ne]

def guess (U : Finset A) (sel : A → A → A) (t : ℕ) (x : A) : Bool :=
  decide (t ≤ wins U (beats sel) x)

theorem cutoff (U : Finset A) (P : A → Prop) [DecidablePred P]
    (sel : A → A → A) (good : Selects P sel) :
    ∃ t ≤ U.card, ∀ x ∈ U, guess U sel t x = decide (P x) := by
  let N := U.filter (fun y => ¬ P y)
  refine ⟨N.card,card_filter_le _ _,?_⟩
  intro x hx
  by_cases px : P x
  · have h : N ⊆ U.filter (fun y => beats sel x y = true) := by
      intro y hy
      obtain ⟨h1,h2⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨h1,(cross good x y px h2).1⟩
    simp [guess, wins, px, card_le_card h]
  · have h : U.filter (fun y => beats sel x y = true) ⊂ N := by
      constructor
      · intro y hy
        obtain ⟨h1,h2⟩ := mem_filter.mp hy
        exact mem_filter.mpr ⟨h1,fun py => by rw [(cross good y x py px).2] at h2; contradiction⟩
      · intro sub
        have := (mem_filter.mp (sub (show x ∈ N from mem_filter.mpr ⟨hx,px⟩))).2
        simp [beats] at this
    simp [guess, wins, px, not_le.mpr (card_lt_card h)]

def cube : ℕ → List (List Bool)
  | 0 => [[]]
  | n+1 => (cube n).map (false :: ·) ++ (cube n).map (true :: ·)

theorem cube_length (n : ℕ) : (cube n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [cube, ih, pow_succ, Nat.mul_two]

theorem cube_width (n : ℕ) (w : List Bool) (h : w ∈ cube n) : w.length = n := by
  induction n generalizing w with
  | zero => simp [cube] at h; simp [h]
  | succ n ih =>
    rcases List.mem_append.mp h with a | a <;>
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp a <;> simp [ih z hz]

theorem cube_nodup (n : ℕ) : (cube n).Nodup := by
  induction n with
  | zero => simp [cube]
  | succ n ih =>
    rw [cube,List.nodup_append]
    refine ⟨ih.map (by simp [Function.Injective]),ih.map (by simp [Function.Injective]),?_⟩
    intro w a v b
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp a
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp b
    simp


def firstMissing (n : ℕ) (C : List (List Bool)) : List Bool :=
  ((cube n).find? fun w => decide (w ∉ C)).getD (List.replicate n false)

theorem firstMissing_spec (n : ℕ) (C : List (List Bool)) (small : C.length < 2^n) :
    (firstMissing n C).length = n ∧ firstMissing n C ∉ C := by
  unfold firstMissing
  cases h : (cube n).find? (fun w => decide (w ∉ C)) with
  | none =>
    have sub : (cube n).toFinset ⊆ C.toFinset := by
      intro w hw
      have := List.find?_eq_none.mp h w (List.mem_toFinset.mp hw)
      simpa using this
    have le := (card_le_card sub).trans (List.toFinset_card_le C)
    rw [List.toFinset_card_of_nodup (cube_nodup n), cube_length] at le
    omega
  | some w =>
    have t := List.find?_some h
    exact ⟨cube_width n w (List.mem_of_find?_eq_some h), by simpa using t⟩

structure Reduction (X A : Type) where
  queries : X → List A
  rule : X → List Bool → Bool

def evaluate (r : Reduction X A) (a : A → Bool) (x : X) : Bool :=
  r.rule x ((r.queries x).map a)

def candidates (r : Reduction X A) (sel : A → A → A) (xs : List X) : List (List Bool) :=
  let U := (xs.flatMap r.queries).toFinset
  (List.range (U.card+1)).map fun t => xs.map (evaluate r (guess U sel t))

def compareBlock (r : Reduction X A) (sel : A → A → A) (xs : List X) : List Bool :=
  firstMissing xs.length (candidates r sel xs)

theorem truth_listed (r : Reduction X A) (sel : A → A → A) (xs : List X)
    (P : A → Prop) [DecidablePred P] (good : Selects P sel)
    (truth : X → Bool) (correct : ∀ x, evaluate r (fun y => decide (P y)) x = truth x) :
    xs.map truth ∈ candidates r sel xs := by
  obtain ⟨t,ht,gt⟩ := cutoff (xs.flatMap r.queries).toFinset P sel good
  apply List.mem_map.mpr
  refine ⟨t,List.mem_range.mpr (by omega),?_⟩
  apply List.map_congr_left
  intro x hx
  rw [← correct x]
  unfold evaluate
  congr 1
  exact List.map_congr_left fun y hy => gt y (List.mem_toFinset.mpr
    (List.mem_flatMap.mpr ⟨x,hx,hy⟩))

omit [LinearOrder A] in
theorem query_count (r : Reduction X A) (xs : List X) (b : ℕ)
    (cost : ∀ x ∈ xs, (r.queries x).length ≤ b) :
    (xs.flatMap r.queries).length ≤ xs.length*b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h := cost x (by simp)
    have t := ih (fun y hy => cost y (by simp [hy]))
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    omega

theorem block_spec (r : Reduction X A) (sel : A → A → A) (xs : List X)
    (P : A → Prop) [DecidablePred P] (good : Selects P sel)
    (truth : X → Bool) (correct : ∀ x, evaluate r (fun y => decide (P y)) x = truth x)
    (b : ℕ) (cost : ∀ x ∈ xs, (r.queries x).length ≤ b)
    (gap : xs.length*b+1 < 2^xs.length) :
    (compareBlock r sel xs).length = xs.length ∧ compareBlock r sel xs ≠ xs.map truth := by
  have le := (List.toFinset_card_le _).trans (query_count r xs b cost)
  have small : (candidates r sel xs).length < 2^xs.length := by
    rw [candidates, List.length_map,List.length_range]
    omega
  obtain ⟨len,miss⟩ := firstMissing_spec _ _ small
  change compareBlock r sel xs ∉ candidates r sel xs at miss
  exact ⟨len,fun e => miss (e.symm ▸ truth_listed r sel xs P good truth correct)⟩


/-- H is the maximum input length and (H+2)^b bounds the number of queries. -/
def arity (H b : ℕ) := ((H+2).log2+1)*(b+2)

theorem enumeration_cost (H b : ℕ) : 2^arity H b ≤ (2*(H+2))^(b+2) := by
  rw [arity,Nat.pow_mul,Nat.pow_succ 2 (H+2).log2,Nat.mul_comm 2 (H+2)]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.log2_self_le (n := H+2) (by omega))) _

theorem enough (H b : ℕ) (large : b < H) :
    arity H b * (H+2)^b + 1 < 2^arity H b := by
  let N := H+2
  have p : 0 < N := by unfold N; omega
  have log : N.log2+1 ≤ N := by
    have h := (Nat.log2_lt (n := N) (k := N) (by omega)).mpr (Nat.lt_two_pow_self)
    omega
  have k : arity H b + 2 ≤ N^2 := by
    have l := Nat.mul_le_mul_right (b+2) log
    have u := Nat.mul_le_mul_left N (show b+2+1 ≤ N by unfold N; omega)
    rw [Nat.mul_succ] at u
    change (N.log2+1)*(b+2)+2 ≤ N^2
    rw [Nat.pow_two]
    have : 2 ≤ N := by unfold N; omega
    omega
  have mul := Nat.mul_le_mul_right (N^b) k
  rw [Nat.add_mul, Nat.mul_comm (N^2), ← Nat.pow_add] at mul
  have pb : 0 < N^b := Nat.pow_pos p
  have ub := Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_log2_self (n := N))) (b+2)
  rw [← Nat.pow_mul] at ub
  change arity H b * N^b + 1 < 2^((N.log2+1)*(b+2))
  omega

def extend (r : Reduction X A) (sel : A → A → A) (xs : List X) (k : ℕ) : List Bool :=
  compareBlock r sel (xs.take k) ++ List.replicate (xs.length-k) false

theorem threshold (r : Reduction X A) (sel : A → A → A) (xs : List X)
    (P : A → Prop) [DecidablePred P] (good : Selects P sel)
    (truth : X → Bool) (correct : ∀ x, evaluate r (fun y => decide (P y)) x = truth x)
    (H b : ℕ) (cost : ∀ x ∈ xs, (r.queries x).length ≤ (H+2)^b)
    (large : b < H) (promise : arity H b ≤ xs.length) :
    (extend r sel xs (arity H b)).length = xs.length ∧
    extend r sel xs (arity H b) ≠ xs.map truth := by
  have len : (xs.take (arity H b)).length = arity H b := by
    rw [List.length_take, Nat.min_eq_left promise]
  obtain ⟨hl,hn⟩ := block_spec r sel (xs.take (arity H b)) P good truth correct _
    (fun x hx => cost x (List.mem_of_mem_take hx)) (by rw [len]; exact enough H b large)
  rw [len] at hl
  unfold extend
  constructor
  · rw [List.length_append, List.length_replicate, hl]; omega
  · intro eq
    have h := congrArg (List.take (arity H b)) eq
    rw [List.take_append_of_le_length hl.ge, List.take_of_length_le hl.le, ← List.map_take] at h
    exact hn h

def chooseMember (truth : X → Bool) (x y : X) := if truth x then x else y

theorem reverse_selector (truth : X → Bool) :
    Selects (fun x => truth x = true) (chooseMember truth) := by
  intro x y
  cases h : truth x <;> simp [chooseMember,h]

/-- Enlarging the scheduling length handles the finite initial segment
without a separate SAT decision table. -/
def schedule (H b : ℕ) := arity (max H (b+1)) b

theorem all_lengths (r : Reduction X A) (sel : A → A → A) (xs : List X)
    (P : A → Prop) [DecidablePred P] (good : Selects P sel)
    (truth : X → Bool) (correct : ∀ x, evaluate r (fun y => decide (P y)) x = truth x)
    (H b : ℕ) (cost : ∀ x ∈ xs, (r.queries x).length ≤ (H+2)^b)
    (promise : schedule H b ≤ xs.length) :
    (extend r sel xs (schedule H b)).length = xs.length ∧
    extend r sel xs (schedule H b) ≠ xs.map truth :=
  threshold r sel xs P good truth correct (max H (b+1)) b
    (fun x hx => (cost x hx).trans (Nat.pow_le_pow_left (by omega) _)) (by omega) promise

def identityReduction (X : Type) : Reduction X X where
  queries x := [x]
  rule _ bs := bs.headD false

theorem identity_spec (truth : X → Bool) (x : X) :
    evaluate (identityReduction X) truth x = truth x := by rfl

theorem logarithmic (H b : ℕ) :
    schedule H b ≤ ((H+2).log2+1) * ((b+3)*(b+2)) := by
  unfold schedule arity
  rw [← Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  rcases le_total H (b+1) with h | h
  · rw [max_eq_right h]
    have l := (Nat.log2_lt (n := b+1+2) (k := b+3) (by omega)).mpr Nat.lt_two_pow_self
    rw [Nat.succ_mul]
    omega
  · rw [max_eq_left h]
    exact Nat.le_mul_of_pos_right _ (by omega)

theorem total_width (r : Reduction X A) (sel : A → A → A) (xs : List X) (k : ℕ) :
    (extend r sel xs k).length = xs.length := by
  have len (n : ℕ) (C : List (List Bool)) : (firstMissing n C).length = n := by
    unfold firstMissing
    cases h : (cube n).find? (fun w => decide (w ∉ C)) with
    | none => simp
    | some w => exact cube_width n w (List.mem_of_find?_eq_some h)
  rw [extend, List.length_append, compareBlock, len, List.length_take, List.length_replicate]
  omega
end ProjectedCensusFV2Selector
#print axioms ProjectedCensusFV2Selector.cross
#print axioms ProjectedCensusFV2Selector.cutoff
#print axioms ProjectedCensusFV2Selector.cube_length
#print axioms ProjectedCensusFV2Selector.cube_width
#print axioms ProjectedCensusFV2Selector.cube_nodup
#print axioms ProjectedCensusFV2Selector.firstMissing_spec
#print axioms ProjectedCensusFV2Selector.truth_listed
#print axioms ProjectedCensusFV2Selector.query_count
#print axioms ProjectedCensusFV2Selector.block_spec
#print axioms ProjectedCensusFV2Selector.enumeration_cost
#print axioms ProjectedCensusFV2Selector.enough
#print axioms ProjectedCensusFV2Selector.threshold
#print axioms ProjectedCensusFV2Selector.reverse_selector
#print axioms ProjectedCensusFV2Selector.all_lengths
#print axioms ProjectedCensusFV2Selector.identity_spec
#print axioms ProjectedCensusFV2Selector.logarithmic
#print axioms ProjectedCensusFV2Selector.total_width
