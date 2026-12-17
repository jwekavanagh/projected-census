module
public import Research.Combinatorics.ProjectedCensusFV2Explicit

/-! Count each comparator call once per seed and each application of the
filter predicate once per live candidate, including on unpromised tuples. -/
@[expose] public section
namespace ProjectedCensusFV2PrefixCost
open ProjectedCensusFV2E ProjectedCensusFV2Hash

abbrev Word := List Bool
variable {Y : Type} [DecidableEq Y]

def pass : List (Reply Word Y) → Finset Word → Finset Word × ℕ
  | [],S => (S,0)
  | r::rs,S =>
    let z := pass rs (S.filter fun x => r.1 x ≠ r.2)
    (z.1,S.card+z.2)

theorem pass_spec (rs : List (Reply Word Y)) (S : Finset Word) :
    (pass rs S).1 = prune rs S ∧ (pass rs S).2 ≤ rs.length*S.card := by
  induction rs generalizing S with
  | nil => simp [pass,prune]
  | cons r rs ih =>
    obtain ⟨eq,le⟩ := ih (S.filter fun x => r.1 x ≠ r.2)
    simp only [pass,prune,eq,List.length_cons,Nat.succ_mul,true_and]
    rw [Nat.add_comm]
    exact Nat.add_le_add (le.trans (Nat.mul_le_mul_left _ (Finset.card_filter_le _ _))) le_rfl

def run (R : ℕ → List (Reply Word Y)) : ℕ → Finset Word × ℕ × ℕ
  | 0 => ({[]},0,0)
  | j+1 =>
    let prev := run R j
    let rs := R (j+1)
    let z := pass rs (grow prev.1)
    (z.1,prev.2.1+rs.length,prev.2.2+z.2)

theorem run_spec (R : ℕ → List (Reply Word Y)) (n c b : ℕ)
    (len : ∀ j < n, (R (j+1)).length = c)
    (cap : ∀ j < n, (decode R j).card ≤ b) :
    (run R n).1 = decode R n ∧ (run R n).2.1 = n*c ∧
    (run R n).2.2 ≤ n*c*(2*b) := by
  induction n with
  | zero => simp [run,decode]
  | succ n ih =>
    obtain ⟨e,u,v⟩ := ih (fun j hj => len j (by omega)) (fun j hj => cap j (by omega))
    have l := len n (by omega)
    obtain ⟨eq,le⟩ := pass_spec (R (n+1)) (grow (decode R n))
    rw [l] at le
    simp only [run,e,u,eq,decode,l,Nat.succ_mul n c,Nat.add_mul (n*c) c,true_and]
    exact Nat.add_le_add v (le.trans (Nat.mul_le_mul_left _
      ((grow_card _).trans (Nat.mul_le_mul_left 2 (cap n (by omega))))))

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [AddCommGroup Y] [Fintype Y]
variable {q : ℕ}

theorem counts (e : Fin q ≃ F) (p : F →+ Y) (sur : Function.Surjective p)
    (ans : ℕ → F × F → Y) (d : ℕ)
    (size : 4*d*(Fintype.card Y)^2 ≤ q) (hk : 2 ≤ Fintype.card Y) :
    let K := Fintype.card Y
    let R := replies e p ans
    (run R d).1 = decode R d ∧ (run R d).2.1 = d*(q*q) ∧
    (run R d).2.2 ≤ d*(q*q)*(4*K^2) := by
  intro K R
  rw [show 4*K^2 = 2*(2*K^2) by omega]
  apply run_spec
  · intro j _
    simp [R,replies,seed_count]
  · intro j hj
    cases j with
    | zero =>
      have : 2^2 ≤ K^2 := Nat.pow_le_pow_left hk 2
      rw [decode,Finset.card_singleton]
      omega
    | succ j =>
      exact (survivor_bound e p sur ans j
        ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hj.le)).trans size) hk).le

open ProjectedCensusFV2Exact ProjectedCensusFV2Coordinates ProjectedCensusFV2Projection ProjectedCensusFV2Enumeration
open ProjectedCensusFV2Masks ProjectedCensusFV2Explicit ProjectedCensusFV8G

def counted (s : Verifier) (d k : ℕ) (D : Data (dimension d k))
    (comp : List Word → Coordinates k) :=
  let _ := D.field
  let p := coordinateProjection D.coords (dimension_bounds d k).1
  run (replies D.index p (fun j i => comp (queries s p readBit k j i))) d

theorem direct (s : Verifier) (d k : ℕ) (hk : 1 ≤ k) (comp : List Word → Coordinates k) :
    let z := counted s d k (parameters d k) comp
    z.1.sort (· ≤ ·) = candidates s d k (parameters d k) comp ∧
    z.2.1 ≤ 64*d^3*(2^k)^4 ∧ z.2.2 ≤ 256*d^3*(2^k)^6 := by
  intro z
  let D := parameters d k
  let _ := D.field
  let _ := D.finite
  let _ := D.dec
  obtain ⟨le,lo,hi⟩ := dimension_bounds d k
  let p := coordinateProjection D.coords le
  have hc := counts D.index p (coordinateProjection_surjective D.coords le)
    (fun j i => comp (queries s p readBit k j i)) d (by rwa [coordinate_card])
    (by rw [coordinate_card]; exact Nat.pow_le_pow_right (show 0 < 2 by decide) hk)
  simp only [coordinate_card] at hc
  have bound : d*(2^dimension d k * 2^dimension d k) ≤ 64*d^3*(2^k)^4 := by
    by_cases h : d = 0
    · simp [h]
    rw [max_eq_right (by omega : 1 ≤ d)] at hi
    exact (Nat.mul_le_mul_left d (Nat.mul_le_mul hi hi)).trans (le_of_eq (by ring))
  refine ⟨congrArg (fun t : Finset Word => t.sort (· ≤ ·)) hc.1,hc.2.1.le.trans bound,?_⟩
  exact hc.2.2.trans ((Nat.mul_le_mul_right _ bound).trans (le_of_eq (by ring)))

end ProjectedCensusFV2PrefixCost

#print axioms ProjectedCensusFV2PrefixCost.pass
#print axioms ProjectedCensusFV2PrefixCost.pass_spec
#print axioms ProjectedCensusFV2PrefixCost.run
#print axioms ProjectedCensusFV2PrefixCost.run_spec
#print axioms ProjectedCensusFV2PrefixCost.counts
#print axioms ProjectedCensusFV2PrefixCost.counted
#print axioms ProjectedCensusFV2PrefixCost.direct
