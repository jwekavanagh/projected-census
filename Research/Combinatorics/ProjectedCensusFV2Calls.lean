module
public import Research.Combinatorics.ProjectedCensusFV2Plan

/-! Every depth processes the entire list of seeds. Materialize the
corresponding list of prepared tuples before charging the comparator. -/
@[expose] public section
namespace ProjectedCensusFV2Calls
open ProjectedCensusFV2Envelope ProjectedCensusFV2WireCodec ProjectedCensusFV2Transducer
open ProjectedCensusFV2Masks ProjectedCensusFV2Bridge ProjectedCensusFV2DirectBounds
open ProjectedCensusFV2TupleClock
open ProjectedCensusFV2Explicit ProjectedCensusFV2Projection ProjectedCensusFV8G
open ProjectedCensusFV2ComparatorCost ProjectedCensusFV2Original ProjectedCensusFV2WireAPI
open ProjectedCensusFV2Fallback ProjectedCensusFV2Uniform ProjectedCensusFV2WireBounds
open ProjectedCensusFV2Plan ProjectedCensusFV2Exact ProjectedCensusFV2Hash
open ProjectedCensusFV2PrefixCost (counted counts)

def issue (s : Verifier) (d l : ℕ) (D : Data (dimension d l)) : List Inputs :=
  let _ := D.field
  let p := coordinateProjection D.coords (dimension_bounds d l).1
  (List.range d).flatMap fun j =>
    (seeds D.index).map fun i => queries s p readBit l (j+1) i

theorem issue_spec (s : Verifier) (d l : ℕ) (D : Data (dimension d l)) (hd : d ≤ s.n)
    (xs : Inputs) (hx : xs ∈ issue s d l D) :
    xs.length = l ∧ ∀ x ∈ xs, x.length ≤ envelope s := by
  obtain ⟨j,hj,hi⟩ := List.mem_flatMap.mp hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hi
  let _ := D.field
  exact query_sizes _ _ _ _ _ _ ((Nat.succ_le_of_lt (List.mem_range.mp hj)).trans hd)

theorem issue_count (s : Verifier) (d l : ℕ) (D : Data (dimension d l)) (hp : 1 ≤ l)
    (f : Inputs → Coordinates l) :
    (issue s d l D).length = (counted s d l D f).2.1 := by
  let _ := D.field
  let _ := D.finite
  let _ := D.dec
  obtain ⟨le,lo,_⟩ := dimension_bounds d l
  let p := coordinateProjection D.coords le
  have h := counts D.index p (coordinateProjection_surjective D.coords le)
    (fun j i => f (queries s p readBit l j i)) d (by rwa [coordinate_card])
    (by rw [coordinate_card]; exact Nat.pow_le_pow_right (show 0 < 2 by decide) hp)
  apply Eq.trans _ h.2.1.symm
  simp [issue,List.length_flatMap,seed_count]

def tuples (P : Plan) (s : Verifier) (d : ℕ) :=
  (issue s d (P.length s) (parameters d (P.length s))).map (P.prepare s)

theorem tuple_spec (A a B : ℕ) (P : Plan) (hp : Fits P A a B) (s : Verifier)
    (d : ℕ) (hd : d ≤ s.n) (ys : Inputs) (hy : ys ∈ tuples P s d) :
    ys.length = P.length s ∧ ∀ y ∈ ys, y.length ≤ common B s := by
  obtain ⟨xs,hx,rfl⟩ := List.mem_map.mp hy
  obtain ⟨len,size⟩ := issue_spec _ _ _ _ hd xs hx
  exact (hp s).2 xs len size

variable {Q K : ℕ} (M : Table Q K)

def fee (C : ℕ) (xs : Inputs) :=
  (serialize xs).length + clock 1 C (serialize xs).length + (algorithm M 1 C (serialize xs)).length

theorem fee_spec (A a B C : ℕ) (P : Plan) (hc : Costed M C) (hp : Fits P A a B)
    (s : Verifier) (d : ℕ) (hd : d ≤ s.n) (ys : Inputs) (hy : ys ∈ tuples P s d) :
    Halted M (clock 1 C (serialize ys).length) (serialize ys) ∧
    fee M C ys ≤ unitCost A a B C (encode s d).length := by
  obtain ⟨len,size⟩ := tuple_spec A a B P hp s d hd ys hy
  have le := tuple_le s d A a B ys (len.le.trans (hp s).1.2) size
  have c := clock_transfer 1 C _ _ _ le
  have out := (reply_count ys).trans le
  refine ⟨(hc ys).1,?_⟩
  unfold fee unitCost perCall
  rw [(hc ys).2]
  omega

def evaluations (C : ℕ) (P : Plan) (s : Verifier) (d : ℕ) :=
  (counted s d (P.length s) (parameters d (P.length s))
    (coordinates (P.length s) (answers M C P s))).2.2

def work (C : ℕ) (P : Plan) (s : Verifier) (d : ℕ) :=
  ((tuples P s d).map (fee M C)).sum + evaluations M C P s d

theorem sum_bound {α : Type} (xs : List α) (g : α → ℕ) (b : ℕ)
    (h : ∀ x ∈ xs, g x ≤ b) : (xs.map g).sum ≤ xs.length*b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih (fun y hy => h y (by simp [hy]))) (h x (by simp))

theorem work_bound (A a B C : ℕ) (P : Plan) (ha : 1 ≤ a) (hc : Costed M C)
    (hp : Fits P A a B) (s : Verifier) (d : ℕ) (hd : d ≤ s.n) :
    work M C P s d ≤ clock a (rate A a B C) (encode s d).length := by
  let f := coordinates (P.length s) (answers M C P s)
  obtain ⟨lo,hi⟩ := (hp s).1
  apply le_trans _ (ProjectedCensusFV2ComparatorCost.budget s d A a B C _ hd ha lo hi f)
  apply Nat.add_le_add _ le_rfl
  rw [← issue_count s d _ _ lo f,← List.length_map (f := P.prepare s)]
  exact sum_bound (tuples P s d) (fee M C) _ fun ys hy => (fee_spec M A a B C P hc hp s d hd ys hy).2

def runAll (C : ℕ) (P : Plan) (s : Verifier) (d : ℕ) :=
  (tuples P s d).map fun xs =>
    let key := serialize xs
    (key,algorithm M 1 C key)

theorem lookup (C : ℕ) (xs : List Inputs) (ys : Inputs) (h : ys ∈ xs) :
    (xs.map (fun zs => (serialize zs,algorithm M 1 C (serialize zs)))).lookup (serialize ys) =
      some (algorithm M 1 C (serialize ys)) := by
  induction xs with
  | nil => simp at h
  | cons z zs ih =>
    by_cases e : serialize ys = serialize z
    · simp [e]
    · have ne : ys ≠ z := fun f => e (congrArg serialize f)
      simpa [List.lookup,beq_eq_false_iff_ne.mpr e] using ih ((List.mem_cons.mp h).resolve_left ne)

def saved (ys : List (List Bool × List Bool)) : Comparator := fun xs =>
  let w := (ys.lookup (serialize xs)).getD []
  fun i => (w[i.val]?).getD false

theorem saved_eq (C : ℕ) (P : Plan) (s : Verifier) (d : ℕ) (xs : Inputs)
    (h : xs ∈ tuples P s d) :
    saved (runAll M C P s d) xs = comparator M C xs := by
  simp only [saved,runAll,lookup M C _ xs h,Option.getD_some]
  rfl

end ProjectedCensusFV2Calls

#print axioms ProjectedCensusFV2Calls.issue
#print axioms ProjectedCensusFV2Calls.issue_spec
#print axioms ProjectedCensusFV2Calls.issue_count
#print axioms ProjectedCensusFV2Calls.tuples
#print axioms ProjectedCensusFV2Calls.tuple_spec
#print axioms ProjectedCensusFV2Calls.fee
#print axioms ProjectedCensusFV2Calls.fee_spec
#print axioms ProjectedCensusFV2Calls.evaluations
#print axioms ProjectedCensusFV2Calls.work
#print axioms ProjectedCensusFV2Calls.sum_bound
#print axioms ProjectedCensusFV2Calls.work_bound
#print axioms ProjectedCensusFV2Calls.runAll
#print axioms ProjectedCensusFV2Calls.lookup
#print axioms ProjectedCensusFV2Calls.saved
#print axioms ProjectedCensusFV2Calls.saved_eq
