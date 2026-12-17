module
public import Research.Combinatorics.ProjectedCensusFV2LiftTable

@[expose] public section
namespace ProjectedCensusFV2BranchTable
open ProjectedCensusFV2Transducer ProjectedCensusFV2Splice ProjectedCensusFV2WireCodec
open ProjectedCensusFV2PolyLoop
variable {q k Q K : ℕ}

open ProjectedCensusFV2LiftTable
variable {r l : ℕ} (M : Table q k) (N : Table r l)

def yes (r : ℕ) (i : Fin (q+1)) := (left r i).succ
def no (q : ℕ) (i : Fin (r+1)) := (right q i).succ

def branch : Table (width q r+1) (max k l) :=
  Fin.cases (motive := fun _ => Bank (max k l) Cell → Answer (width q r+1) (max k l))
    (fun t => some (if t 0 = some true then yes r (0 : Fin (q+1)) else no q (0 : Fin (r+1)),
      fun _ => (none,none),none))
    (merge (op M (le_max_left k l) (yes r)) (fun _ => none) (op N (le_max_right k l) (no q)))

theorem pos (i : Fin (q+1)) : branch M N (yes r i) = op M (le_max_left k l) (yes r) i := by
  simp only [branch,yes,Fin.cases_succ,merge_left]

theorem neg (i : Fin (r+1)) : branch M N (no q i) = op N (le_max_right k l) (no q) i := by
  simp only [branch,no,Fin.cases_succ,merge_right]

theorem popped (x : Word) (b : Bool) (k K : ℕ) :
    (fun i : Fin (K+1) => push none (push none ((if i = 0 then b::x else []).tail))) =
      extend k K (fun j => if j = 0 then x else []) [] := by
  funext i
  simp only [extend,push,Option.toList_none,List.nil_append,Fin.ext_iff,Fin.val_zero]
  split_ifs <;> first | rfl | omega

theorem enter_yes (x : Word) : tick (branch M N) (start (true::x)) =
    some (embed (yes r) (start (k := k) x)) := by
  simp only [tick,branch,start,Fin.cases_zero,ite_true,List.head?_cons,Option.map_some,embed]
  congr 2
  exact popped x true _ _

theorem enter_no (x : Word) : tick (branch M N) (start (false::x)) =
    some (embed (no q) (start (k := l) x)) := by
  simp only [tick,branch,start,Fin.cases_zero,ite_true,List.head?_cons,Option.map_some,embed,
    Option.some.injEq,Bool.false_eq_true,ite_false]
  congr 2
  exact popped x false _ _
end ProjectedCensusFV2BranchTable

#print axioms ProjectedCensusFV2BranchTable.yes
#print axioms ProjectedCensusFV2BranchTable.no
#print axioms ProjectedCensusFV2BranchTable.branch
#print axioms ProjectedCensusFV2BranchTable.pos
#print axioms ProjectedCensusFV2BranchTable.neg
#print axioms ProjectedCensusFV2BranchTable.popped
#print axioms ProjectedCensusFV2BranchTable.enter_yes
#print axioms ProjectedCensusFV2BranchTable.enter_no
