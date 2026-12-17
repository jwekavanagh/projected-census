module
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.OfFn
public import Mathlib.Tactic.ByContra
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! FV8 initial proof candidates. These statements cover specific finite and
semantic obligations only; they do not assert a uniform complexity collapse. -/

@[expose] public section
namespace ProjectedCensusFV8

open scoped BigOperators

/-- Double counting: some column meets the average incidence threshold.
For a census use the zero-one incidence matrix of the retained records. -/
theorem greedy_average (R K D : ℕ) (hK : 0 < K)
    (a : Fin R → Fin K → ℕ)
    (hrow : ∀ i, (∑ j : Fin K, a i j) = D) :
    ∃ j : Fin K, R * D ≤ K * (∑ i : Fin R, a i j) := by
  classical
  let hits : Fin K → ℕ := fun j => ∑ i : Fin R, a i j
  change ∃ j : Fin K, R * D ≤ K * hits j
  have hs : (∑ j : Fin K, hits j) = R * D := by
    calc
      (∑ j : Fin K, hits j) = ∑ i : Fin R, ∑ j : Fin K, a i j := by
        dsimp only [hits]
        rw [Finset.sum_comm]
      _ = R * D := by simp [hrow, Nat.mul_comm]
  by_contra! hn
  have hh : (∑ j : Fin K, (K * hits j + 1)) ≤ ∑ _j : Fin K, R * D := by
    apply Finset.sum_le_sum
    intro j _
    have h := hn j
    omega
  have hleft : (∑ j : Fin K, (K * hits j + 1)) = K * (R * D) + K := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hs] <;> simp
  have hright : (∑ _j : Fin K, R * D) = K * (R * D) := by
    simp [Nat.mul_comm]
  rw [hleft, hright] at hh
  omega

/-- Removing the selected records gives an exact natural-number contraction. -/
theorem greedy_step (R K D hit : ℕ) (hD : D ≤ K) (hhit : hit ≤ R)
    (havg : R * D ≤ K * hit) : K * (R - hit) ≤ (K - D) * R := by
  have h1 : K * (R - hit) + K * hit = K * R := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hhit]
  have h2 : (K - D) * R + D * R = K * R := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hD]
  have h3 : D * R ≤ K * hit := by simpa [Nat.mul_comm] using havg
  omega

/-- Exact discrete decay; no floating-point or logarithm convention is needed. -/
theorem greedy_decay (K D : ℕ) (R : ℕ → ℕ)
    (hstep : ∀ j, K * R (j + 1) ≤ (K - D) * R j) (t : ℕ) :
    K ^ t * R t ≤ (K - D) ^ t * R 0 := by
  induction t with
  | zero => simp
  | succ j ih =>
    calc
      K ^ (j + 1) * R (j + 1) = K ^ j * (K * R (j + 1)) := by
        rw [pow_succ, Nat.mul_assoc]
      _ ≤ K ^ j * ((K - D) * R j) := Nat.mul_le_mul_left _ (hstep j)
      _ = (K - D) * (K ^ j * R j) := by ac_rfl
      _ ≤ (K - D) * ((K - D) ^ j * R 0) := Nat.mul_le_mul_left _ ih
      _ = (K - D) ^ (j + 1) * R 0 := by rw [pow_succ]; ac_rfl

/-- The stopping test follows from the exact decay bound. -/
theorem greedy_exhausted (K D : ℕ) (R : ℕ → ℕ)
    (hstep : ∀ j, K * R (j + 1) ≤ (K - D) * R j) (t : ℕ)
    (hsmall : (K - D) ^ t * R 0 < K ^ t) : R t = 0 := by
  have h := greedy_decay K D R hstep t
  by_contra hn
  have hpos : 1 ≤ R t := by omega
  have hl := Nat.mul_le_mul_left (K ^ t) hpos
  rw [Nat.mul_one] at hl
  omega

/-- An index outside the selected table is rejected, not assigned a default fiber. -/
def selectedDecode {X L F : Type} {C slots : ℕ}
    (maps : Fin C → X ≃ L × F) (labels : Fin C → L)
    (index : Fin slots) (free : F) : Option X :=
  if h : index.val < C then
    some ((maps ⟨index.val, h⟩).symm (labels ⟨index.val, h⟩, free))
  else none

/-- Exact coverage equivalence, allowing arbitrary overlap between selected fibers. -/
theorem decode_iff_covered {X L F : Type} {C slots : ℕ}
    (maps : Fin C → X ≃ L × F) (labels : Fin C → L) (A : X → Prop)
    (hslots : C ≤ slots) :
    (∃ i : Fin slots, ∃ f : F, ∃ x : X,
      selectedDecode maps labels i f = some x ∧ A x) ↔
    (∃ x : X, A x ∧ ∃ j : Fin C, (maps j x).1 = labels j) := by
  constructor
  · rintro ⟨i, f, x, hdec, hA⟩
    by_cases hi : i.val < C
    · have hx : (maps ⟨i.val, hi⟩).symm (labels ⟨i.val, hi⟩, f) = x := by
        simpa [selectedDecode, hi] using hdec
      refine ⟨x, hA, ⟨i.val, hi⟩, ?_⟩
      rw [← hx]
      simp
    · simp [selectedDecode, hi] at hdec
  · rintro ⟨x, hA, j, hj⟩
    let i : Fin slots := ⟨j.val, lt_of_lt_of_le j.isLt hslots⟩
    have hi : i.val < C := j.isLt
    have he : (⟨i.val, hi⟩ : Fin C) = j := by
      apply Fin.ext
      rfl
    refine ⟨i, (maps j x).2, x, ?_, hA⟩
    simp only [selectedDecode, dif_pos hi, he]
    have hp : (labels j, (maps j x).2) = maps j x := by
      rw [← hj] <;> simp
    rw [hp] <;> simp

/-- At the half-cap, fixed p-1 index bits suffice; optimizing to ceil(log2 C)
is unnecessary for strict shortening. The balanced bijections remain inputs. -/
theorem shortening_preserves_sat {v p C : ℕ}
    (maps : Fin C → Fin (2 ^ v) ≃ Fin (2 ^ p) × Fin (2 ^ (v - p)))
    (labels : Fin C → Fin (2 ^ p)) (A : Fin (2 ^ v) → Prop)
    (hcap : C ≤ 2 ^ (p - 1))
    (hcover : (∃ x, A x) → ∃ x, A x ∧ ∃ j : Fin C, (maps j x).1 = labels j) :
    (∃ i : Fin (2 ^ (p - 1)), ∃ f : Fin (2 ^ (v - p)), ∃ x,
       selectedDecode maps labels i f = some x ∧ A x) ↔ (∃ x, A x) := by
  constructor
  · intro h
    obtain ⟨x, hx, _⟩ := (decode_iff_covered maps labels A hcap).mp h
    exact ⟨x, hx⟩
  · intro h
    exact (decode_iff_covered maps labels A hcap).mpr (hcover h)

/-- The fixed-width variant reduces the witness width by exactly one bit. -/
theorem shortening_width (v p : ℕ) (hp : 0 < p) (hv : p ≤ v) :
    (p - 1) + (v - p) = v - 1 ∧ (p - 1) + (v - p) < v := by
  omega

/-- Explicit binary truth tables; source wires are indexed by natural numbers. -/
inductive Gate where
  | constant : Bool → Gate
  | binary : ℕ → ℕ → Bool → Bool → Bool → Bool → Gate

def Gate.eval (g : Gate) (read : ℕ → Bool) : Bool :=
  match g with
  | .constant b => b
  | .binary i j b00 b01 b10 b11 =>
      if read i then (if read j then b11 else b10)
      else (if read j then b01 else b00)

def Gate.rename (g : Gate) (f : ℕ → ℕ) : Gate :=
  match g with
  | .constant b => .constant b
  | .binary i j b00 b01 b10 b11 => .binary (f i) (f j) b00 b01 b10 b11

/-- Local correctness of source-wire relabeling. -/
theorem gate_rename_eval (g : Gate) (f : ℕ → ℕ) (read : ℕ → Bool) :
    (g.rename f).eval read = g.eval (fun i => read (f i)) := by
  cases g <;> rfl

def readWire (wires : List Bool) (i : ℕ) : Bool := (wires[i]?).getD false

/-- Straight-line execution appends each newly computed gate value exactly once.
This is a total semantics; the well-formedness predicate is a separate obligation. -/
def run (wires : List Bool) : List Gate → List Bool
  | [] => wires
  | g :: gs => run (wires ++ [g.eval (readWire wires)]) gs

def Gate.valid (g : Gate) (n : ℕ) : Prop :=
  match g with
  | .constant _ => True
  | .binary i j _ _ _ _ => i < n ∧ j < n

def wellFormed (n : ℕ) : List Gate → Prop
  | [] => True
  | g :: gs => g.valid n ∧ wellFormed (n + 1) gs

/-- A decoder and an already relabeled verifier share one list of wires. -/
theorem run_append (wires : List Bool) (a b : List Gate) :
    run wires (a ++ b) = run (run wires a) b := by
  induction a generalizing wires with
  | nil => rfl
  | cons g gs ih =>
    simp [run, ih]

theorem run_length (wires : List Bool) (gates : List Gate) :
    (run wires gates).length = wires.length + gates.length := by
  induction gates generalizing wires with
  | nil => simp [run]
  | cons g gs ih => simp [run, ih] <;> omega

/-- Composition preserves topological validity when the verifier has been relabeled. -/
theorem wellFormed_append (n : ℕ) (a b : List Gate) :
    wellFormed n (a ++ b) ↔ wellFormed n a ∧ wellFormed (n + a.length) b := by
  induction a generalizing n with
  | nil => simp [wellFormed]
  | cons g gs ih =>
    have hn : n + (gs.length + 1) = (n + 1) + gs.length := by omega
    simp only [List.cons_append, wellFormed, List.length_cons, ih, hn, and_assoc]

/-- One-copy composition has additive gate count, not multiplicative growth. -/
theorem composition_gate_count (decoder verifier : List Gate) :
    (decoder ++ verifier).length = decoder.length + verifier.length := by
  simp

end ProjectedCensusFV8

#print axioms ProjectedCensusFV8.greedy_average
#print axioms ProjectedCensusFV8.greedy_step
#print axioms ProjectedCensusFV8.greedy_decay
#print axioms ProjectedCensusFV8.greedy_exhausted
#print axioms ProjectedCensusFV8.decode_iff_covered
#print axioms ProjectedCensusFV8.shortening_preserves_sat
#print axioms ProjectedCensusFV8.shortening_width
#print axioms ProjectedCensusFV8.gate_rename_eval
#print axioms ProjectedCensusFV8.run_append
#print axioms ProjectedCensusFV8.run_length
#print axioms ProjectedCensusFV8.wellFormed_append
#print axioms ProjectedCensusFV8.composition_gate_count
