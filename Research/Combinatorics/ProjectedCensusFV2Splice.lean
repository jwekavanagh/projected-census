module
public import Research.Combinatorics.ProjectedCensusFV2Transducer

/-! Sequential composition. Disjoint work stacks, one stack for the
reversed intermediate output, one transfer phase. No unbounded alphabet,
advice or oracle transition. -/
@[expose] public section
namespace ProjectedCensusFV2Splice
open ProjectedCensusFV2WireCodec ProjectedCensusFV2Transducer
variable {q r k l : ℕ}

abbrev width (m n : ℕ) := m+1+(n+1)
abbrev Bank (k : ℕ) (α : Type) := Fin (k+1) → α
abbrev Answer (q k : ℕ) := Option (Fin (q+1) × Bank k Patch × Cell)

def left (r : ℕ) (i : Fin (q+1)) : Fin (width q r+1) := Fin.castAdd (r+2) i
def mid (q r : ℕ) : Fin (width q r+1) := Fin.natAdd (q+1) (0 : Fin (r+2))
def right (q : ℕ) (i : Fin (r+1)) : Fin (width q r+1) := Fin.natAdd (q+1) i.succ

def merge {α : Type} (f : Bank k α) (a : α) (g : Bank l α) : Bank (width k l) α :=
  Fin.addCases (m := k+1) (n := l+2) (motive := fun _ => α) f (Fin.cases a g)

theorem merge_left {α : Type} (f : Bank k α) (a : α) (g : Bank l α) (i : Fin (k+1)) :
    merge f a g (left l i) = f i := by simp [merge,left]
theorem merge_mid {α : Type} (f : Bank k α) (a : α) (g : Bank l α) :
    merge f a g (mid k l) = a := by simp [merge,mid]
theorem merge_right {α : Type} (f : Bank k α) (a : α) (g : Bank l α) (i : Fin (l+1)) :
    merge f a g (right k i) = g i := by simp [merge,right]

theorem ext {α : Type} (f g : Bank (width k l) α)
    (h : ∀ i : Fin (k+1), f (left l i) = g (left l i)) (e : f (mid k l) = g (mid k l))
    (u : ∀ i : Fin (l+1), f (right k i) = g (right k i)) : f = g := by
  funext i
  exact Fin.addCases (m := k+1) (n := l+2) (motive := fun j => f j = g j) h
    (fun j => Fin.cases (motive := fun t => f (Fin.natAdd (k+1) t) = g (Fin.natAdd (k+1) t)) e u j) i

def keep (x : Cell) : Patch := (x,none)

def write (b : Cell) (x : Cell) : Patch := (b,x)

def send (M : Table q k) (r l : ℕ) (i : Fin (q+1)) (top : Bank (width k l) Cell) :
    Answer (width q r) (width k l) :=
  match M i (fun j => top (left l j)) with
  | none => some (mid q r,fun j => keep (top j),none)
  | some (i',f,b) => some (left r i',
    merge f (write b (top (mid k l))) (fun j => keep (top (right k j))),none)

def transfer (q r k l : ℕ) (top : Bank (width k l) Cell) :
    Answer (width q r) (width k l) :=
  match top (mid k l) with
  | none => some (right q (0 : Fin (r+1)),fun j => keep (top j),none)
  | some b => some (mid q r,merge (fun j => keep (top (left l j))) (none,none)
      (fun j => write (if j = 0 then some b else none) (top (right k j))),none)

def receive (N : Table r l) (q k : ℕ) (i : Fin (r+1)) (top : Bank (width k l) Cell) :
    Answer (width q r) (width k l) :=
  (N i (fun j => top (right k j))).map fun (i',f,b) =>
    (right q i',merge (fun j => keep (top (left l j))) (keep (top (mid k l))) f,b)

def chain (M : Table q k) (N : Table r l) : Table (width q r) (width k l) :=
  Fin.addCases (m := q+1) (n := r+2) (motive := fun _ => Bank (width k l) Cell → Answer (width q r) (width k l))
    (send M r l) (Fin.cases (transfer q r k l) (receive N q k))

theorem send_eq (M : Table q k) (N : Table r l) (i : Fin (q+1)) :
    chain M N (left r i) = send M r l i := by simp [chain,left]

theorem transfer_eq (M : Table q k) (N : Table r l) :
    chain M N (mid q r) = transfer q r k l := by simp [chain,mid]

theorem receive_eq (M : Table q k) (N : Table r l) (i : Fin (r+1)) :
    chain M N (right q i) = receive N q k i := by simp [chain,right]

end ProjectedCensusFV2Splice

#print axioms ProjectedCensusFV2Splice.left
#print axioms ProjectedCensusFV2Splice.mid
#print axioms ProjectedCensusFV2Splice.right
#print axioms ProjectedCensusFV2Splice.merge
#print axioms ProjectedCensusFV2Splice.merge_left
#print axioms ProjectedCensusFV2Splice.merge_mid
#print axioms ProjectedCensusFV2Splice.merge_right
#print axioms ProjectedCensusFV2Splice.ext
#print axioms ProjectedCensusFV2Splice.keep
#print axioms ProjectedCensusFV2Splice.write
#print axioms ProjectedCensusFV2Splice.send
#print axioms ProjectedCensusFV2Splice.transfer
#print axioms ProjectedCensusFV2Splice.receive
#print axioms ProjectedCensusFV2Splice.chain
#print axioms ProjectedCensusFV2Splice.send_eq
#print axioms ProjectedCensusFV2Splice.transfer_eq
#print axioms ProjectedCensusFV2Splice.receive_eq
