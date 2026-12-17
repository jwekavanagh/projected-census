module
public import Research.Combinatorics.ProjectedCensusFV2ChildTime

@[expose] public section
namespace ProjectedCensusFV2Frontier
open ProjectedCensusFV2RootTable ProjectedCensusFV2RootSearch
open ProjectedCensusFV2Roots (Bi face)
variable {K : Type} [Field K] [DecidableEq K]

abbrev Node (K : Type) := List Bool × Table K

def descend (k b : ℕ) (q : Node K) (u : Bool) : List (Node K) :=
  if test k q.2 u = 0 then [(q.1 ++ [u],child k b q.2 (digit K u))] else []

def children (k b : ℕ) (q : Node K) := descend k b q false ++ descend k b q true

def front (k : ℕ) : ℕ → ℕ → Node K → List (Node K)
  | 0,_,q => [q]
  | d+1,b,q => (children k b q).flatMap (front k d (b+k))

def finish (b : ℕ) (q : Node K) := if leaf b q.2 then [q.1] else []

theorem step (k d b : ℕ) (q : Node K) :
    front k (d+1) b q = (front k d b q).flatMap (children k (b+d*k)) := by
  induction d generalizing b q with
  | zero => simp [front]
  | succ d ih =>
    rw [front,front,List.flatMap_assoc,Nat.succ_mul,show b+(d*k+k) = b+k+d*k by omega]
    exact congrArg (fun f => (children k b q).flatMap f) (funext (ih (b+k)))

theorem output (k d b : ℕ) (q : Node K) :
    (front k d b q).flatMap (finish (b+d*k)) = (run k d b q.2).1.map (q.1 ++ ·) := by
  induction d generalizing b q with
  | zero => by_cases e : leaf b q.2 <;> simp [front,run,finish,e]
  | succ d ih =>
    rw [front,run,Nat.succ_mul,show b+(d*k+k) = b+k+d*k by omega]
    simp only [children,List.flatMap_append,List.map_append]
    have side (u : Bool) :
        ((descend k b q u).flatMap (front k d (b+k))).flatMap (finish (b+k+d*k)) =
          (branch k b q.2 u (run k d (b+k))).1.map (q.1 ++ ·) := by
      by_cases e : test k q.2 u = 0
      · simp [branch,descend,e,ih,Function.comp_def]
      simp [branch,descend,e]
    exact congrArg₂ List.append (side false) (side true)

theorem width (k d b : ℕ) (q : Node K) :
    (front k d b q).length ≤ (run k d b q.2).2 + 1 := by
  induction d generalizing b q with
  | zero => simp [front,run]
  | succ d ih =>
    have side (u : Bool) :
        ((descend k b q u).flatMap (front k d (b+k))).length ≤
          (branch k b q.2 u (run k d (b+k))).2 := by
      by_cases e : test k q.2 u = 0
      · simpa [branch,descend,e] using ih (b+k) (q.1 ++ [u],child k b q.2 (digit K u))
      simp [branch,descend,e]
    rw [front,run,children,List.flatMap_append,List.length_append]
    exact (Nat.add_le_add (side false) (side true)).trans (Nat.le_succ _)

end ProjectedCensusFV2Frontier

#print axioms ProjectedCensusFV2Frontier.descend
#print axioms ProjectedCensusFV2Frontier.children
#print axioms ProjectedCensusFV2Frontier.front
#print axioms ProjectedCensusFV2Frontier.finish
#print axioms ProjectedCensusFV2Frontier.step
#print axioms ProjectedCensusFV2Frontier.output
#print axioms ProjectedCensusFV2Frontier.width
