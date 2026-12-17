module
public import Research.Combinatorics.ProjectedCensusFV2Logged

/-! Conditional on a fixed machine solving singleton enumeration, this
bounds all calls in the actual search log in terms of the original SAT
input length. The cost metric includes bit transfers and machine clocks.
It excludes the caller's local computation. -/
@[expose] public section
namespace ProjectedCensusFV2Oracle
open ProjectedCensusFV8 ProjectedCensusFV8B ProjectedCensusFV8C ProjectedCensusFV8D
open ProjectedCensusFV8E ProjectedCensusFV8F ProjectedCensusFV8G
open ProjectedCensusFV2Envelope ProjectedCensusFV2Original ProjectedCensusFV2Masks
open ProjectedCensusFV2Uniform ProjectedCensusFV2Bounded ProjectedCensusFV2Fallback
open ProjectedCensusFV2WireAPI ProjectedCensusFV2WireBounds ProjectedCensusFV2WireCodec
open ProjectedCensusFV2Transducer
open ProjectedCensusFV2Logged ProjectedCensusFV2Charges ProjectedCensusFV2Requests
variable {Q K : ℕ} (M : Table Q K)

def originalClock (a A : ℕ) := exponent a (coefficient a A) (4*input+1)

theorem bill (a A : ℕ) (ha : 1 ≤ a) (x : Word) :
    total M a A (solve (algorithm M a A) x).2 ≤ clock a (originalClock a A) x.length ∧
    ∀ r ∈ (solve (algorithm M a A) x).2, (ask r).length ≤ wireSize.val (budget x) := by
  unfold solve
  split
  · rename_i hm
    cases hv : checked x with
    | none => simp [total]
    | some v =>
      obtain ⟨hn,hg,_⟩ := checked_sound x v hv
      have le : v.n ≤ budget x := by unfold budget; omega
      let f := algorithm M a A
      obtain ⟨tail,e⟩ := contained _ hm v f le
      have h := aggregate M a A _ ha hm v le hg (toCNF (adapt f))
      have hs := (size_spec _ hm v (toCNF (adapt f)) le hg).2
      rw [e] at h hs
      constructor
      · apply le_trans _ (clock_transfer a (coefficient a A) (4*input+1) x.length (budget x) le_rfl)
        apply le_trans _ h
        simp [total,f]
      · intro r hr
        exact hs r (List.mem_append_left _ hr)
  · simp [total]

theorem reconstruction (a A : ℕ) (ha : 1 ≤ a) (h : Enumerates M a A) (x : Word) :
    let out := solve (algorithm M a A) x
    (∀ w, out.1 = some w → ValidWitness x w ∧ w.length ≤ x.length) ∧
    (out.1 = none ↔ ¬ SAT x) ∧
    total M a A out.2 ≤ clock a (originalClock a A) x.length ∧
    ∀ r ∈ out.2, Halted M (allowance a A (budget x)) (ask r) ∧
      readReply (result M (allowance a A (budget x)) (ask r)) =
        toCNF (adapt (algorithm M a A)) r.1 r.2 := by
  intro out
  have hs := (ProjectedCensusFV2Transducer.search M a A ha h).2.2 x
  rw [← solve_eq] at hs
  obtain ⟨cost,bounded⟩ := bill M a A ha x
  exact ⟨hs.1,hs.2,cost,fun r hr => common M a A _ h r (bounded r hr)⟩

theorem polynomial (A : ℕ) (x : Word) :
    total M 1 A (solve (algorithm M 1 A) x).2 ≤ (2*(x.length+2))^(originalClock 1 A) :=
  (bill M 1 A le_rfl x).1.trans (clock_one _ _)

end ProjectedCensusFV2Oracle

#print axioms ProjectedCensusFV2Oracle.originalClock
#print axioms ProjectedCensusFV2Oracle.bill
#print axioms ProjectedCensusFV2Oracle.reconstruction
#print axioms ProjectedCensusFV2Oracle.polynomial
