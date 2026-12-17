module
public import Research.Combinatorics.ProjectedCensusFV2Triple
public import Research.Combinatorics.ProjectedCensusFV2Time

/-! Fixed finite-state scans with one optional output per bit and one
optional final bit. The compiler includes an explicit halt state. -/
@[expose] public section
namespace ProjectedCensusFV2Stream
open ProjectedCensusFV2Triple ProjectedCensusFV2WireCodec ProjectedCensusFV2Time
open ProjectedCensusFV2Transducer ProjectedCensusFV2Envelope

variable {L : Type} (δ : L → Bool → L × Cell) (endBit : L → Cell)

def scan (p : L) : Word → Word
  | [] => (endBit p).toList
  | b::xs => push (δ p b).2 (scan (δ p b).1 xs)

def code : Code (Option L)
  | none,_,_,_ => none
  | some p,none,_,_ => some (none,.stay,.stay,.stay,endBit p)
  | some p,some b,_,_ => some (some (δ p b).1,.pop,.stay,.stay,(δ p b).2)

def live (p : Option L) (x v : Word) : Frame (Option L) := ⟨p,x,[],[],v⟩

theorem path (p : L) (x v : Word) :
    Steps (code δ endBit) (x.length+1) (live (some p) x v)
      (live none [] ((scan δ endBit p x).reverse ++ v)) := by
  induction x generalizing p v with
  | nil =>
    apply one
    simp only [scan,live,step,code,List.head?_nil,Option.map_some,ProjectedCensusFV2Triple.modify]
    cases endBit p <;> rfl
  | cons b x ih =>
    have e := ih (δ p b).1 (push (δ p b).2 v)
    have t : step (code δ endBit) (live (some p) (b::x) v) =
        some (live (some (δ p b).1) x (push (δ p b).2 v)) := rfl
    have u := join _ (one _ t) e
    rw [Nat.add_comm 1] at u
    rw [List.length_cons,scan,push,List.reverse_append,List.append_assoc]
    have eq : (δ p b).2.toList.reverse = (δ p b).2.toList := by cases (δ p b).2 <;> rfl
    rw [eq]
    exact u

theorem linear [DecidableEq L] (p : L) (ls : List L) (all : ∀ l, l ∈ ls) :
    Time 1 (scan δ endBit p) := by
  let labels : List (Option L) := none::ls.map some
  have complete (i : Option L) : i ∈ some p::labels := by
    cases i with
    | none => simp [labels]
    | some i => simp [labels,all]
  apply (polynomial _).mpr
  refine ⟨1,1,enlarge (fun n => n+1) _ _ ?_ (by intro n; simp)⟩
  refine ⟨_,_,ProjectedCensusFV2Triple.compile (code δ endBit) (some p) labels,fun x => ?_⟩
  obtain ⟨stop,eq⟩ := finish (code δ endBit) (some p) labels complete x _ _ (path δ endBit p x []) rfl
  exact ⟨stop,by simpa [live] using eq⟩

end ProjectedCensusFV2Stream

#print axioms ProjectedCensusFV2Stream.scan
#print axioms ProjectedCensusFV2Stream.code
#print axioms ProjectedCensusFV2Stream.live
#print axioms ProjectedCensusFV2Stream.path
#print axioms ProjectedCensusFV2Stream.linear
