module
public import Research.Combinatorics.ProjectedCensusFV2Requests

/-! Sum of the enumerator clocks and the input/output bit counts over
the whole eager schedule. Caller-side generation and processing are separate. -/
@[expose] public section
namespace ProjectedCensusFV2Charges
open ProjectedCensusFV8 ProjectedCensusFV8B ProjectedCensusFV8C ProjectedCensusFV8D
open ProjectedCensusFV8E ProjectedCensusFV8F ProjectedCensusFV8G
open ProjectedCensusFV2Envelope ProjectedCensusFV2Original ProjectedCensusFV2Inverse
open ProjectedCensusFV2Uniform ProjectedCensusFV2Bounded ProjectedCensusFV2Fallback
open ProjectedCensusFV2WireAPI ProjectedCensusFV2WireBounds ProjectedCensusFV2WireCodec
open ProjectedCensusFV2Transducer
open ProjectedCensusFV2Requests

variable {Q K : ℕ} (M : Table Q K)

def allowance (a A m : ℕ) := clock a (exponent a A wireSize) m

def charge (a A : ℕ) (r : Request) :=
  (ask r).length + clock a A (ask r).length + (algorithm M a A (ask r)).length

def total (a A : ℕ) (rs : List Request) := (rs.map (charge M a A)).sum

theorem common (a A m : ℕ) (h : Enumerates M a A) (r : Request)
    (hr : (ask r).length ≤ wireSize.val m) :
    Halted M (allowance a A m) (ask r) ∧
    readReply (result M (allowance a A m) (ask r)) =
      toCNF (adapt (algorithm M a A)) r.1 r.2 := by
  have halt := h.1 (compiled r.1 r.2) r.2 (extent_spec r.1 r.2).1
  obtain ⟨stop,agree⟩ := stable M _ _ _ halt (clock_transfer a A _ _ _ hr)
  exact ⟨stop,congrArg readReply agree⟩

theorem sum_le (a A m : ℕ) (rs : List Request)
    (h : ∀ r ∈ rs, (ask r).length ≤ wireSize.val m) :
    total M a A rs ≤ rs.length * (wireSize.val m + allowance a A m + allowance a A m) := by
  induction rs with
  | nil => simp [total]
  | cons r rs ih =>
    have hr := h r (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    have hc := clock_transfer a A _ _ _ hr
    have hw := writes M a A (compiled r.1 r.2) r.2 (extent_spec r.1 r.2).1
    simp only [total,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    rw [Nat.add_comm]
    exact Nat.add_le_add ht (Nat.add_le_add (Nat.add_le_add hr hc) (hw.trans hc))

def power (P : Bound) := P.coeff.log2+1+P.deg

theorem dyadic (P : Bound) (m a : ℕ) (ha : 1 ≤ a) :
    P.val m ≤ clock a (power P) m := by
  apply (P.dyadic m).trans
  exact Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left _ (by simpa using Nat.pow_le_pow_right (show 0 < bits m by unfold bits; omega) ha))

def coefficient (a A : ℕ) :=
  power calls + (power wireSize + exponent a A wireSize + 1 + exponent a A wireSize + 1)

theorem plus (a U V m : ℕ) :
    clock a U m + clock a V m ≤ clock a (U+V+1) m := by
  have h : 0 < bits m ^ a := Nat.pow_pos (by unfold bits; omega)
  unfold clock
  apply le_trans (b := 2^((U+V)*bits m^a) + 2^((U+V)*bits m^a))
  · exact Nat.add_le_add (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega)))
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega)))
  rw [← Nat.mul_two,← Nat.pow_succ,Nat.succ_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem aggregate (a A m : ℕ) (ha : 1 ≤ a) (hm : 1 < m) (v : Verifier)
    (hn : v.n ≤ m) (hg : v.gs.length ≤ m) (E : Enumerator) :
    total M a A (requests m hm v E) ≤ clock a (coefficient a A) m := by
  obtain ⟨len,size⟩ := size_spec m hm v E hn hg
  apply (sum_le M a A m _ size).trans
  unfold coefficient
  rw [show ∀ U V, clock a (U+V) m = clock a U m * clock a V m from
    fun U V => by rw [clock,clock,clock,Nat.add_mul,Nat.pow_add]]
  apply Nat.mul_le_mul (len.trans (dyadic _ m a ha))
  apply le_trans _ (plus _ _ _ _)
  apply Nat.add_le_add _ le_rfl
  exact (Nat.add_le_add (dyadic _ m a ha) le_rfl).trans (plus _ _ _ _)

end ProjectedCensusFV2Charges

#print axioms ProjectedCensusFV2Charges.allowance
#print axioms ProjectedCensusFV2Charges.charge
#print axioms ProjectedCensusFV2Charges.total
#print axioms ProjectedCensusFV2Charges.common
#print axioms ProjectedCensusFV2Charges.sum_le
#print axioms ProjectedCensusFV2Charges.power
#print axioms ProjectedCensusFV2Charges.dyadic
#print axioms ProjectedCensusFV2Charges.coefficient
#print axioms ProjectedCensusFV2Charges.plus
#print axioms ProjectedCensusFV2Charges.aggregate
