import Research.Combinatorics.ProjectedCensusFV2Field
import Research.Combinatorics.ProjectedCensusBinaryLinear
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace ProjectedCensusFV2Span
open Research.ProjectedCensus.BinaryLinear (Vec)
open ProjectedCensusFV2Field

def zeroV {n : Nat} : Vec n := fun _ => false
def xorV {n : Nat} (x y : Vec n) : Vec n := fun i => x i != y i

inductive Span {n : Nat} (bs : List (Vec n)) : Vec n → Prop where
  | zero : Span bs zeroV
  | gen {x} : x ∈ bs → Span bs x
  | add {x y} : Span bs x → Span bs y → Span bs (xorV x y)

theorem span_mono {n : Nat} {bs cs : List (Vec n)}
    (h : ∀ x ∈ bs, x ∈ cs) {x : Vec n} (hx : Span bs x) : Span cs x := by
  induction hx with
  | zero => exact Span.zero
  | gen hm => exact Span.gen (h _ hm)
  | add _ _ ihx ihy => exact Span.add ihx ihy

theorem xor_cancel {n : Nat} (x p : Vec n) : xorV (xorV x p) p = x := by
  funext i
  cases hx : x i <;> cases hp : p i <;> simp [xorV, hx, hp]

-- Pick the first column with a nonzero coordinate, not a vector in the span.
def pick {n : Nat} (i : Fin n) : List (Vec n) → Option (Vec n)
  | [] => none
  | x :: xs => if x i then some x else pick i xs

theorem pick_sound {n : Nat} (i : Fin n) (bs : List (Vec n)) (p : Vec n)
    (h : pick i bs = some p) : p ∈ bs ∧ p i = true := by
  induction bs with
  | nil => simp [pick] at h
  | cons b bs ih =>
    cases hb : b i with
    | false =>
      obtain ⟨hm, ht⟩ := ih (by simpa [pick, hb] using h)
      exact ⟨List.mem_cons_of_mem _ hm, ht⟩
    | true =>
      have he : b = p := by simpa [pick, hb] using h
      subst p
      exact ⟨by simp, hb⟩

theorem pick_none {n : Nat} (i : Fin n) (bs : List (Vec n))
    (h : pick i bs = none) : ∀ b ∈ bs, b i = false := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    cases hb : b i with
    | true => simp [pick, hb] at h
    | false =>
      have ht : pick i bs = none := by simpa [pick, hb] using h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hb
      · exact ih ht x hx

def clearAt {n : Nat} (i : Fin n) (p x : Vec n) : Vec n :=
  if x i then xorV x p else x

theorem clear_zero {n : Nat} (i : Fin n) (p : Vec n) :
    clearAt i p zeroV = zeroV := by simp [clearAt, zeroV]

theorem clear_add {n : Nat} (i : Fin n) (p x y : Vec n) :
    clearAt i p (xorV x y) = xorV (clearAt i p x) (clearAt i p y) := by
  funext j
  cases hx : x i <;> cases hy : y i <;>
    simp [clearAt, xorV, hx, hy] <;>
    cases x j <;> cases y j <;> cases p j <;> rfl

theorem clear_coord {n : Nat} (i : Fin n) (p x : Vec n) (hp : p i = true) :
    clearAt i p x i = false := by
  cases hx : x i <;> simp [clearAt, xorV, hx, hp]

theorem clear_preserves {n : Nat} (i j : Fin n) (p x : Vec n)
    (hp : p j = false) (hx : x j = false) : clearAt i p x j = false := by
  cases hi : x i <;> simp [clearAt, xorV, hi, hp, hx]

theorem span_clear_forward {n : Nat} (i : Fin n) (p : Vec n)
    (bs : List (Vec n)) {x : Vec n} (h : Span bs x) :
    Span (bs.map (clearAt i p)) (clearAt i p x) := by
  induction h with
  | zero => rw [clear_zero]; exact Span.zero
  | gen hm => exact Span.gen (List.mem_map.mpr ⟨_, hm, rfl⟩)
  | add _ _ ihx ihy => rw [clear_add]; exact Span.add ihx ihy

theorem clear_in_span {n : Nat} (i : Fin n) (p : Vec n)
    (bs : List (Vec n)) (hp : Span bs p) {x : Vec n} (hx : Span bs x) :
    Span bs (clearAt i p x) := by
  cases hi : x i with
  | false => simpa [clearAt, hi] using hx
  | true => simpa [clearAt, hi] using Span.add hx hp

theorem span_clear_lift {n : Nat} (i : Fin n) (p : Vec n)
    (bs : List (Vec n)) (hp : p ∈ bs) {z : Vec n}
    (hz : Span (bs.map (clearAt i p)) z) : Span bs z := by
  induction hz with
  | zero => exact Span.zero
  | gen hm =>
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
    exact clear_in_span i p bs (Span.gen hp) (Span.gen hx)
  | add _ _ ihx ihy => exact Span.add ihx ihy

theorem span_clear_iff {n : Nat} (i : Fin n) (p : Vec n)
    (bs : List (Vec n)) (hp : p ∈ bs) (x : Vec n) :
    Span (bs.map (clearAt i p)) (clearAt i p x) ↔ Span bs x := by
  constructor
  · intro h
    have hz := span_clear_lift i p bs hp h
    cases hi : x i with
    | false => simpa [clearAt, hi] using hz
    | true =>
      have hxp : Span bs (xorV x p) := by simpa [clearAt, hi] using hz
      simpa only [xor_cancel] using Span.add hxp (Span.gen hp)
  · exact span_clear_forward i p bs

def step {n : Nat} (i : Fin n) (bs : List (Vec n)) (x : Vec n) :
    List (Vec n) × Vec n :=
  match pick i bs with
  | none => (bs, x)
  | some p => (bs.map (clearAt i p), clearAt i p x)

theorem step_iff {n : Nat} (i : Fin n) (bs : List (Vec n)) (x : Vec n) :
    Span (step i bs x).1 (step i bs x).2 ↔ Span bs x := by
  cases h : pick i bs with
  | none => simp [step, h]
  | some p => simpa [step, h] using span_clear_iff i p bs (pick_sound i bs p h).1 x

theorem step_columns_zero {n : Nat} (i : Fin n) (bs : List (Vec n)) (x : Vec n) :
    ∀ b ∈ (step i bs x).1, b i = false := by
  cases h : pick i bs with
  | none => simpa [step, h] using pick_none i bs h
  | some p =>
    intro b hb
    simp only [step, h] at hb
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb
    exact clear_coord i p y (pick_sound i bs p h).2

theorem step_preserves_zero {n : Nat} (i j : Fin n) (bs : List (Vec n)) (x : Vec n)
    (hz : ∀ b ∈ bs, b j = false) : ∀ b ∈ (step i bs x).1, b j = false := by
  cases h : pick i bs with
  | none => simpa [step, h] using hz
  | some p =>
    intro b hb
    simp only [step, h] at hb
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
    exact clear_preserves i j p y (hz p (pick_sound i bs p h).1) (hz y hy)

def eliminate {n : Nat} : List (Fin n) → List (Vec n) → Vec n → List (Vec n) × Vec n
  | [], bs, x => (bs, x)
  | i :: is, bs, x =>
    let s := step i bs x
    eliminate is s.1 s.2

theorem eliminate_iff {n : Nat} (is : List (Fin n)) (bs : List (Vec n)) (x : Vec n) :
    Span (eliminate is bs x).1 (eliminate is bs x).2 ↔ Span bs x := by
  induction is generalizing bs x with
  | nil => rfl
  | cons i is ih =>
    simp only [eliminate]
    exact (ih _ _).trans (step_iff i bs x)

theorem eliminate_columns_zero {n : Nat} (is : List (Fin n)) (bs : List (Vec n))
    (x : Vec n) (j : Fin n) (h : j ∈ is ∨ ∀ b ∈ bs, b j = false) :
    ∀ b ∈ (eliminate is bs x).1, b j = false := by
  induction is generalizing bs x with
  | nil =>
    rcases h with h | h
    · simp at h
    · exact h
  | cons i is ih =>
    simp only [eliminate]
    apply ih
    rcases h with hm | hz
    · rcases List.mem_cons.mp hm with he | ht
      · subst j
        exact Or.inr (step_columns_zero i bs x)
      · exact Or.inl ht
    · exact Or.inr (step_preserves_zero i j bs x hz)

theorem span_zero {n : Nat} (bs : List (Vec n))
    (hz : ∀ b ∈ bs, b = zeroV) {x : Vec n} (hx : Span bs x) : x = zeroV := by
  induction hx with
  | zero => rfl
  | gen hm => exact hz _ hm
  | add _ _ ihx ihy => rw [ihx, ihy]; rfl

def checkZero {n : Nat} (x : Vec n) : Bool := (List.finRange n).all (fun i => !x i)

theorem checkZero_iff {n : Nat} (x : Vec n) : checkZero x = true ↔ x = zeroV := by
  constructor
  · intro h
    funext i
    have hi := Research.ProjectedCensus.BinaryLinear.all_member (fun j => !x j)
      (List.finRange n) h i (by simp)
    cases hx : x i <;> simp [hx, zeroV] at hi ⊢
  · rintro rfl
    simp [checkZero, zeroV]

def member {n : Nat} (bs : List (Vec n)) (x : Vec n) : Bool :=
    checkZero (eliminate (List.finRange n) bs x).2

theorem member_iff {n : Nat} (bs : List (Vec n)) (x : Vec n) :
    member bs x = true ↔ Span bs x := by
  let s := eliminate (List.finRange n) bs x
  have hz : ∀ b ∈ s.1, b = zeroV := by
    intro b hb
    funext j
    exact eliminate_columns_zero (List.finRange n) bs x j (Or.inl (by simp)) b hb
  change checkZero s.2 = true ↔ Span bs x
  rw [checkZero_iff]
  constructor
  · intro he
    apply (eliminate_iff (List.finRange n) bs x).mp
    change Span s.1 s.2
    rw [he]
    exact Span.zero
  · intro h
    exact span_zero s.1 hz ((eliminate_iff (List.finRange n) bs x).mpr h)

theorem step_length {n : Nat} (i : Fin n) (bs : List (Vec n)) (x : Vec n) :
    (step i bs x).1.length = bs.length := by
  cases h : pick i bs <;> simp [step, h]

theorem eliminate_length {n : Nat} (is : List (Fin n)) (bs : List (Vec n)) (x : Vec n) :
    (eliminate is bs x).1.length = bs.length := by
  induction is generalizing bs x with
  | nil => rfl
  | cons i is ih => simp only [eliminate]; rw [ih, step_length]

-- Abstract coordinate encoding; its executable field implementation is separate.
section Field
variable {K : Type*} [Field K] {n : Nat}

theorem image_span_sound (h2 : (1 : K) + 1 = 0) (enc : K → Vec n)
    (e0 : enc 0 = zeroV) (ea : ∀ x y, enc (x+y) = xorV (enc x) (enc y))
    (bs : List K) {v : Vec n} (h : Span (bs.map (fun b => enc (artin b))) v) :
    ∃ u : K, enc (artin u) = v := by
  induction h with
  | zero => exact ⟨0, by simp [artin, e0]⟩
  | gen hm =>
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hm
    exact ⟨b, rfl⟩
  | add _ _ ihx ihy =>
    obtain ⟨x, rfl⟩ := ihx
    obtain ⟨y, rfl⟩ := ihy
    exact ⟨x+y, by rw [artin_add h2, ea]⟩

theorem image_span_complete (h2 : (1 : K) + 1 = 0) (enc : K → Vec n)
    (e0 : enc 0 = zeroV) (ea : ∀ x y, enc (x+y) = xorV (enc x) (enc y))
    (bs : List K) : ∀ u ∈ binarySums bs, Span (bs.map (fun b => enc (artin b))) (enc (artin u)) := by
  induction bs with
  | nil =>
    intro u hu
    have he : u = 0 := by simpa [binarySums] using hu
    subst u
    simpa [artin, e0] using (Span.zero : Span ([] : List (Vec n)) zeroV)
  | cons b bs ih =>
    have lift : ∀ v ∈ bs.map (fun b => enc (artin b)), v ∈ (b::bs).map (fun b => enc (artin b)) := by
      intro v hv
      exact List.mem_cons_of_mem _ hv
    intro u hu
    rw [binarySums] at hu
    rcases List.mem_append.mp hu with hu | hu
    · exact span_mono lift (ih u hu)
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hu
      rw [artin_add h2, ea]
      exact Span.add (Span.gen (by simp)) (span_mono lift (ih y hy))

def imageTest (enc : K → Vec n) (bs : List K) (b : K) : Bool :=
    member (bs.map (fun u => enc (artin u))) (enc b)

theorem imageTest_spec (h2 : (1 : K) + 1 = 0) (enc : K → Vec n)
    (ei : Function.Injective enc) (e0 : enc 0 = zeroV)
    (ea : ∀ x y, enc (x+y) = xorV (enc x) (enc y))
    (bs : List K) (spans : ∀ x : K, x ∈ binarySums bs) (b : K) :
    imageTest enc bs b = true ↔ ∃ u : K, artin u = b := by
  unfold imageTest
  rw [member_iff]
  constructor
  · intro h
    obtain ⟨u, hu⟩ := image_span_sound h2 enc e0 ea bs h
    exact ⟨u, ei hu⟩
  · rintro ⟨u, rfl⟩
    exact image_span_complete h2 enc e0 ea bs u (spans u)

theorem scan_with_elimination [Finite K] (h2 : (1 : K) + 1 = 0)
    (enc : K → Vec n) (ei : Function.Injective enc) (e0 : enc 0 = zeroV)
    (ea : ∀ x y, enc (x+y) = xorV (enc x) (enc y))
    (bs : List K) (spans : ∀ x : K, x ∈ binarySums bs) :
    ∃ c, firstOutside (imageTest enc bs) bs = some c ∧ (quadratic c).Monic ∧
      (quadratic c).natDegree = 2 ∧ Irreducible (quadratic c) ∧
      testsUsed (imageTest enc bs) bs ≤ bs.length :=
  scan_irreducible h2 bs spans (imageTest enc bs) (imageTest_spec h2 enc ei e0 ea bs spans)
end Field
end ProjectedCensusFV2Span

#print axioms ProjectedCensusFV2Span.span_mono
#print axioms ProjectedCensusFV2Span.xor_cancel
#print axioms ProjectedCensusFV2Span.pick_sound
#print axioms ProjectedCensusFV2Span.pick_none
#print axioms ProjectedCensusFV2Span.clear_zero
#print axioms ProjectedCensusFV2Span.clear_add
#print axioms ProjectedCensusFV2Span.clear_coord
#print axioms ProjectedCensusFV2Span.clear_preserves
#print axioms ProjectedCensusFV2Span.span_clear_forward
#print axioms ProjectedCensusFV2Span.clear_in_span
#print axioms ProjectedCensusFV2Span.span_clear_lift
#print axioms ProjectedCensusFV2Span.span_clear_iff
#print axioms ProjectedCensusFV2Span.step_iff
#print axioms ProjectedCensusFV2Span.step_columns_zero
#print axioms ProjectedCensusFV2Span.step_preserves_zero
#print axioms ProjectedCensusFV2Span.eliminate_iff
#print axioms ProjectedCensusFV2Span.eliminate_columns_zero
#print axioms ProjectedCensusFV2Span.span_zero
#print axioms ProjectedCensusFV2Span.checkZero_iff
#print axioms ProjectedCensusFV2Span.member_iff
#print axioms ProjectedCensusFV2Span.step_length
#print axioms ProjectedCensusFV2Span.eliminate_length
#print axioms ProjectedCensusFV2Span.image_span_sound
#print axioms ProjectedCensusFV2Span.image_span_complete
#print axioms ProjectedCensusFV2Span.imageTest_spec
#print axioms ProjectedCensusFV2Span.scan_with_elimination
