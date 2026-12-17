module
public import Research.Combinatorics.ProjectedCensusFV2Frontier

@[expose] public section
namespace ProjectedCensusFV2PositiveDepth
open Polynomial ProjectedCensusFV2Roots ProjectedCensusFV2RootTable
open ProjectedCensusFV2RootSearch ProjectedCensusFV2Frontier
variable {F : Type} [Field F] [DecidableEq F] {k b : ℕ} {A : Table F} {P : Bi F}

theorem width (d : ℕ) (w : List Bool) (h : Models k b A P) (hp : face P ≠ 0) :
    (front k (d+1) b (w,A)).length ≤ (face P).natDegree := by
  induction d generalizing w b A P with
  | zero =>
    have one (u : Bool) :
        (descend k b (w,A) u).length ≤ (face P).rootMultiplicity (digit F u) := by
      simp only [descend,test_spec h]
      split
      next root => exact (rootMultiplicity_pos hp).mpr root
      exact Nat.zero_le _
    simpa [front,children] using (Nat.add_le_add (one false) (one true)).trans (binary_budget _)
  | succ d ih =>
    have one (u : Bool) :
        ((descend k b (w,A) u).flatMap (front k (d+1) (b+k))).length ≤
          (face P).rootMultiplicity (digit F u) := by
      simp only [descend,test_spec h]
      split
      next root =>
        obtain ⟨n,Q,e,hq,m⟩ := child_spec h hp (digit F u)
        obtain ⟨hn,deg⟩ := child_degree P hp _ n Q e
        rw [List.flatMap_cons,List.flatMap_nil,List.append_nil]
        exact (ih _ m hq).trans (deg.trans hn)
      exact Nat.zero_le _
    rw [front,children,List.flatMap_append,List.length_append]
    exact (Nat.add_le_add (one false) (one true)).trans (binary_budget _)

theorem branches (d : ℕ) (h : Models k b A P) (hp : P ≠ 0) :
    (front k (d+1) b ([],reduce k b A)).length ≤ k := by
  obtain ⟨n,Q,eq,hq⟩ := normalize P hp
  exact (width d [] (reduced h eq hq).2 hq).trans ((face_degree P Q n eq).trans h.1)

end ProjectedCensusFV2PositiveDepth

#print axioms ProjectedCensusFV2PositiveDepth.width
#print axioms ProjectedCensusFV2PositiveDepth.branches
