module
public import Research.Combinatorics.ProjectedCensusFV8G
public import Research.Combinatorics.ProjectedCensusBinaryLinear

/-! Candidate bridge to the FV8-G projection/inverse interfaces. No proof
that Gauss-Jordan succeeds for every invertible matrix is asserted. -/
@[expose] public section
namespace ProjectedCensusFV2B
open Research.ProjectedCensus.BinaryLinear
open ProjectedCensusFV8C ProjectedCensusFV8E ProjectedCensusFV8G

theorem checkIdentity_complete {n : Nat} (M : Mat n n) (h : M=identity n) :
    checkIdentity M=true := by
  subst M
  simp [checkIdentity]

theorem checkedPlan_iff {n : Nat} (M : Mat n n) :
    checkedPlan M = some (gaussPlan M) ↔ matrixReplay (gaussPlan M) M = identity n := by
  constructor
  · intro h; exact (checkedPlan_sound _ _ h).1
  · intro h; simp [checkedPlan,checkIdentity_complete _ h]

theorem certified_inverse {n : Nat} (M : Mat n n)
    (h : matrixReplay (gaussPlan M) M = identity n) :
    ∀ w : Vec n, matVec (inverseMatrix (gaussPlan M)) (matVec M w)=w :=
  inverse_left _ _ h

-- The query-size proof needs the support list length, not just bounded
-- wire indices. Distinctness of the emitted support supplies that bound.
theorem row_support_bound (n : Nat) (r : Row) (hn : r.wires.Nodup)
    (hb : ∀ i ∈ r.wires, i<n) : r.wires.length ≤ n := by
  have hs : r.wires.toFinset ⊆ Finset.range n := by
    intro i hi
    exact Finset.mem_range.mpr (hb i (List.mem_toFinset.mp hi))
  have hc := Finset.card_le_card hs
  rwa [List.toFinset_card_of_nodup hn,Finset.card_range] at hc

-- Convert a universal balanced family for bounded numeric words into the
-- specific accepted-set contract used by the existing reduction.
def projectionDataOf (p B D : Nat) (family : Nat → List (List Row))
    (width : ∀ n rows, rows ∈ family n → rows.length=p)
    (bounded : ∀ n rows, rows ∈ family n → ∀ row ∈ rows, ∀ i ∈ row.wires, i<n)
    (balanced : ∀ n, p<n → ∀ S : Finset Nat, S ⊆ Finset.range (2^n) → B≤S.card →
      ∃ rows ∈ family n, D≤(S.image (projValue n rows)).card) : ProjectionData p B D where
  family := family
  width := width
  bounded := bounded
  balanced := by
    intro s hs hB
    apply balanced s.n hs (acceptedSet s.n s.o s.gs) _ (by omega)
    intro x hx
    exact (Finset.mem_filter.mp hx).1

end ProjectedCensusFV2B
#print axioms ProjectedCensusFV2B.checkIdentity_complete
#print axioms ProjectedCensusFV2B.checkedPlan_iff
#print axioms ProjectedCensusFV2B.certified_inverse
#print axioms ProjectedCensusFV2B.row_support_bound
#print axioms ProjectedCensusFV2B.projectionDataOf
