module
public import Research.Combinatorics.ProjectedCensusFV2Explicit
public import Research.Combinatorics.ProjectedCensusFV2Uniform
public import Research.Combinatorics.ProjectedCensusFV2Envelope

@[expose] public section
namespace ProjectedCensusFV2Bridge

open ProjectedCensusFV2Exact ProjectedCensusFV2Projection ProjectedCensusFV2Masks
open ProjectedCensusFV2Original ProjectedCensusFV2Uniform ProjectedCensusFV2Envelope
open ProjectedCensusFV8 ProjectedCensusFV8C ProjectedCensusFV8D ProjectedCensusFV8G

abbrev Inputs := List (List Bool)
abbrev Comparator := (xs : Inputs) → Fin xs.length → Bool

def answer (C : Comparator) (xs : Inputs) (i : Nat) : Bool :=
  if h : i < xs.length then C xs ⟨i,h⟩ else false

def coordinates (k : Nat) (f : Inputs → Nat → Bool) (xs : Inputs) : Coordinates k :=
  fun i => digit (f xs i.val)

theorem translate (k L : Nat) (f : Inputs → Nat → Bool)
    (h : Excludes (fun i v => v i) k L f) :
    Excludes readBit k L (coordinates k f) := by
  intro xs len size eq
  apply h xs len size
  intro i hi
  have hk := hi.trans_eq len
  have hd : ∀ b, bit (digit b) = b := by decide
  simpa only [readBit, hk, ↓reduceDIte, coordinates, hd] using eq i hi

def decoder (a : Verifier → Nat) (f : Verifier → Inputs → Nat → Bool) :
    CircuitList := ProjectedCensusFV2Explicit.enumerate a (fun s => coordinates (a s) (f s))

theorem decoder_correct (a : Verifier → Nat) (f : Verifier → Inputs → Nat → Bool)
    (pos : ∀ s, 1 ≤ a s) (ok : ∀ s, Excludes (fun i v => v i) (a s) (envelope s) (f s)) :
    Covers (decoder a f) ∧
    ∀ x, (∀ w, search (decoder a f) x = some w → ValidWitness x w ∧ w.length ≤ x.length) ∧
      (search (decoder a f) x = none ↔ ¬ SAT x) := by
  have cover : Covers (decoder a f) :=
    (ProjectedCensusFV2Explicit.enumeration a pos _ (fun s => translate _ _ _ (ok s))).1
  exact ⟨cover,search_spec _ cover⟩

def arity (A a : Nat) (s : Verifier) := A * bits (envelope s) ^ a + 1

theorem threshold (C : Comparator) (g : Nat → Nat) (A a : Nat)
    (growth : ∀ n, g n ≤ A*bits n^a)
    (correct : Threshold g (fun i v => v i) (answer C)) :
    let D := decoder (arity A a) (fun _ => answer C)
    Covers D ∧ ∀ x, (∀ w, search D x = some w → ValidWitness x w ∧ w.length ≤ x.length) ∧
      (search D x = none ↔ ¬ SAT x) := by
  apply decoder_correct _ _ (fun s => Nat.succ_pos _)
  intro s
  apply threshold_adapter g _ _ correct
  intro n hn
  apply (growth n).trans
  apply Nat.le_succ_of_le
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  apply Nat.succ_le_succ
  exact Nat.le_of_lt_succ ((Nat.log2_lt (n := n+2) (by omega)).mpr
    (lt_of_le_of_lt (Nat.add_le_add_right hn 2) Nat.lt_log2_self))

def common (B : Nat) (s : Verifier) := B + 4 * envelope s + 6

theorem exact_arity (C : Comparator) (k : Nat → Nat) (A a N : Nat)
    (growth : ∀ H ≥ N, 1 ≤ k H ∧ k H ≤ A*bits H^a)
    (correct : ∀ H ≥ N, ExactAt H (k H) (fun i v => v i) (answer C)) :
    ∃ B, (∀ s, k (common B s) + 2*envelope s + 2 ≤ common B s) ∧
      let D := decoder (fun s => k (common B s)) (fun s xs => answer C (padded (common B s) xs))
      Covers D ∧ ∀ x, (∀ w, search D x = some w → ValidWitness x w ∧ w.length ≤ x.length) ∧
        (search D x = none ↔ ¬ SAT x) := by
  obtain ⟨M,hM⟩ := dom (2*A) a
  let B := N + M
  have big (s : Verifier) : N ≤ common B s := by unfold common B; omega
  have room (s : Verifier) : k (common B s) + 2*envelope s + 2 ≤ common B s := by
    have h := hM (common B s + 2) (by unfold common B; omega)
    rw [Nat.mul_assoc] at h
    have u := (growth _ (big s)).2
    unfold bits at u
    unfold common at *
    omega
  refine ⟨B,room,?_⟩
  apply decoder_correct _ _ (fun s => (growth _ (big s)).1)
  intro s
  exact exact_adapter _ _ _ _ _ (correct _ (big s)) (room s)

end ProjectedCensusFV2Bridge

#print axioms ProjectedCensusFV2Bridge.answer
#print axioms ProjectedCensusFV2Bridge.coordinates
#print axioms ProjectedCensusFV2Bridge.translate
#print axioms ProjectedCensusFV2Bridge.decoder
#print axioms ProjectedCensusFV2Bridge.decoder_correct
#print axioms ProjectedCensusFV2Bridge.arity
#print axioms ProjectedCensusFV2Bridge.threshold
#print axioms ProjectedCensusFV2Bridge.common
#print axioms ProjectedCensusFV2Bridge.exact_arity
