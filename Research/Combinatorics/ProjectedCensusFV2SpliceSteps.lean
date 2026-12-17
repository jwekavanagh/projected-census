module
public import Research.Combinatorics.ProjectedCensusFV2Splice

@[expose] public section
namespace ProjectedCensusFV2SpliceSteps
open ProjectedCensusFV2WireCodec ProjectedCensusFV2Transducer
variable {q r k l : ℕ}
open ProjectedCensusFV2Splice

def first (r l : ℕ) (s : State q k) : State (width q r) (width k l) :=
  ⟨left r s.label,merge s.tapes s.rev (fun _ => []),[]⟩

def copying (q r l : ℕ) (old : Stacks k) (src dst : Word) : State (width q r) (width k l) :=
  ⟨mid q r,merge old src (fun i => if i = 0 then dst else []),[]⟩

def last (q : ℕ) (old : Stacks k) (s : State r l) : State (width q r) (width k l) :=
  ⟨right q s.label,merge old [] s.tapes,s.rev⟩

theorem hold (w : Word) : push (keep w.head?).1 (push (keep w.head?).2 w.tail) = w := by
  cases w <;> rfl

theorem emit (w : Word) (b : Cell) :
    push (write b w.head?).1 (push (write b w.head?).2 w.tail) = push b w := by
  cases w <;> rfl

variable (M : Table q k) (N : Table r l)

theorem initial (x : Word) :
    first r l (start (q := q) (k := k) x) = start x := by
  unfold first start
  congr 1
  apply ProjectedCensusFV2Splice.ext
  · intro i
    rw [merge_left]
    have h : left l i = 0 ↔ i = 0 := by rw [Fin.ext_iff,Fin.ext_iff]; rfl
    simp [h]
  · rw [merge_mid]
    have h : mid k l ≠ 0 := by simp [mid,Fin.ext_iff]
    simp [h]
  · intro i
    rw [merge_right]
    have h : right k i ≠ 0 := by
      intro e
      have u : k+1+i.succ.val = 0 := congrArg Fin.val e
      omega
    simp [h]

theorem begin_tick (s : State q k) :
    tick (chain M N) (first r l s) = some (match tick M s with
      | some t => first r l t
      | none => copying q r l s.tapes s.rev []) := by
  simp only [tick,first,send_eq,send,merge_left,merge_mid,merge_right]
  cases M s.label (fun i => (s.tapes i).head?) with
  | none =>
    simp only [Option.map_none,Option.map_some,copying,hold,ite_self]
    rfl
  | some data =>
    obtain ⟨j,f,b⟩ := data
    simp only [Option.map_some]
    congr 2
    apply ProjectedCensusFV2Splice.ext
    · intro i; simp only [merge_left]
    · simp only [merge_mid,emit]
    · intro i; simp only [merge_right,hold]

theorem end_tick (old : Stacks k) (s : State r l) :
    tick (chain M N) (last q old s) = (tick N s).map (last q old) := by
  simp only [tick,last,receive_eq,receive,merge_left,merge_mid,merge_right]
  cases N s.label (fun i => (s.tapes i).head?) with
  | none => rfl
  | some data =>
    obtain ⟨j,f,b⟩ := data
    simp only [Option.map_some,last]
    congr 2
    apply ProjectedCensusFV2Splice.ext
    · intro i; simp only [merge_left,hold]
    · simp only [merge_mid,hold]
    · intro i; simp only [merge_right]

theorem transfer_tick (old : Stacks k) (src dst : Word) (b : Bool) :
    tick (chain M N) (copying q r l old (b::src) dst) =
      some (copying q r l old src (b::dst)) := by
  simp only [tick,copying,transfer_eq,transfer,merge_mid,List.head?_cons,Option.map_some]
  congr 2
  apply ProjectedCensusFV2Splice.ext
  · intro i; simp only [merge_left,hold]
  · simp only [merge_mid]; rfl
  · intro i
    simp only [merge_right,emit]
    split <;> rfl

theorem transfer_done (old : Stacks k) (dst : Word) :
    tick (chain M N) (copying q r l old [] dst) = some (last q old (start dst)) := by
  simp only [tick,copying,transfer_eq,transfer,merge_mid,List.head?_nil,Option.map_some,hold]
  rfl

end ProjectedCensusFV2SpliceSteps

#print axioms ProjectedCensusFV2SpliceSteps.first
#print axioms ProjectedCensusFV2SpliceSteps.copying
#print axioms ProjectedCensusFV2SpliceSteps.last
#print axioms ProjectedCensusFV2SpliceSteps.hold
#print axioms ProjectedCensusFV2SpliceSteps.emit
#print axioms ProjectedCensusFV2SpliceSteps.initial
#print axioms ProjectedCensusFV2SpliceSteps.begin_tick
#print axioms ProjectedCensusFV2SpliceSteps.end_tick
#print axioms ProjectedCensusFV2SpliceSteps.transfer_tick
#print axioms ProjectedCensusFV2SpliceSteps.transfer_done
