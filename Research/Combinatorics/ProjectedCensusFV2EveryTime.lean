module
public import Research.Combinatorics.ProjectedCensusFV2FieldWire

@[expose] public section
namespace ProjectedCensusFV2EveryTime
open ProjectedCensusFV2Triple ProjectedCensusFV2WireCodec ProjectedCensusFV2Time
open ProjectedCensusFV2Transducer
open ProjectedCensusFV2Envelope (Bound num input entry)
open ProjectedCensusFV2PolyLoop
open ProjectedCensusFV8C (encodeNat)
open ProjectedCensusFV8F (msbValue)
open ProjectedCensusFV2Stream (scan)
open ProjectedCensusFV2PairPoly
open ProjectedCensusFV8G (word_length word_value)
variable {α : Type} {x : α → Word}
open ProjectedCensusFV2UnaryParts (pieces)
open ProjectedCensusFV2SkipBits (plus)
open ProjectedCensusFV2Envelope (serialize reply_count)
open ProjectedCensusFV2RangeLoop (Index params row generate)
open ProjectedCensusFV2UnaryMath (params_spec)
open ProjectedCensusFV2ListScan (pack strip data emit)
open ProjectedCensusFV2ListEmit (each loop mapWords mapBits)
open ProjectedCensusFV2UnaryEq (branch)
open ProjectedCensusFV2WordOps
open ProjectedCensusFV2TupleClock (entry_length)
open ProjectedCensusFV2BitTab
open ProjectedCensusFV2Exact (digit bit bit_sum)
open ProjectedCensusFV2Search (Bits)
variable {b : α → ℕ} {v w z : (i : α) → Bits (b i)}
open ProjectedCensusFV2FieldWire


def every := scan (fun (p a : Bool) => (p && a,none)) some

theorem every_eq (l : Word) (p : Bool) : every p l = [p && l.all id] := by
  induction l generalizing p with
  | nil => simp [every,scan]
  | cons a l ih =>
    change every (p && a) l = _
    rw [ih]
    simp [Bool.and_assoc]

theorem check {l : α → Word} (h : Poly x l) : BitTime x (fun i => (l i).all id) := by
  have t : Time 1 (every true) :=
    ProjectedCensusFV2Stream.linear _ _ _ [false,true] (by intro p; cases p <;> decide)
  simpa [every_eq] using thenRun h (applyTime _ t)

theorem range (n : α → ℕ) (f : α → ℕ → Bool) (hn : NatTime x n)
    (h : BitTime (params x n) (fun a => f a.val.1 a.val.2)) :
    BitTime x (fun i => (List.range (n i)).all (f i)) := by
  have e (i : α) : (List.ofFn (fun j : Fin (n i) => f i j.val)).all id =
      (List.range (n i)).all (f i) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true,List.mem_ofFn,List.mem_range,id_eq]
    constructor
    · intro u j hj
      exact u _ ⟨⟨j,hj⟩,rfl⟩
    · rintro u _ ⟨j,rfl⟩
      exact u j j.isLt
  simpa only [e] using check (tab n (fun i j => f i j.val) hn h)

variable {β : α → Type}

def inputs (x : α → Word) (enc : (i : α) → β i → Word) (a : Sigma β) :=
  entry (x a.1) ++ enc a.1 a.2

theorem predicate (enc : (i : α) → β i → Word) (f : (i : α) → β i → Bool)
    (h : BitTime (inputs x enc) (fun a => f a.1 a.2)) :
    ∃ p : α → Word → Bool, each x (fun i w => [p i w]) ∧ ∀ i u, p i (enc i u) = f i u := by
  obtain ⟨g,t,e⟩ := ProjectedCensusFV2Totalize.extend h
  refine ⟨fun i w => (g (entry (x i) ++ w)).headD false,?_,?_⟩
  · have ht : Time 1 (ProjectedCensusFV2TruthTable.firstBit false) :=
      ProjectedCensusFV2Stream.linear _ _ _ [false,true] (by intro p; cases p <;> decide)
    simpa only [each,ProjectedCensusFV2TruthTable.first_eq] using
      thenRun (applyTime (fun a : α × Word => entry (x a.1) ++ a.2) t) (applyTime _ ht)
  · intro i u
    change (g (inputs x enc ⟨i,u⟩)).headD false = _
    rw [e]
    rfl

theorem all (l : (i : α) → List (β i)) (enc : (i : α) → β i → Word)
    (f : (i : α) → β i → Bool) (hl : Poly x (fun i => serialize ((l i).map (enc i))))
    (h : BitTime (inputs x enc) (fun a => f a.1 a.2)) :
    BitTime x (fun i => (l i).all (f i)) := by
  obtain ⟨p,hp,e⟩ := predicate enc f h
  simpa only [List.map_map,Function.comp_def,e,List.all_map,id_eq] using
    check (mapBits _ p hl hp)

theorem choose (l : (i : α) → List (β i)) (enc : (i : α) → β i → Word)
    (f : (i : α) → β i → Bool) (d : (i : α) → β i)
    (hl : Poly x (fun i => serialize ((l i).map (enc i))))
    (h : BitTime (inputs x enc) (fun a => f a.1 a.2))
    (hd : Poly x (fun i => enc i (d i))) :
    Poly x (fun i => enc i (((l i).find? (f i)).getD (d i))) := by
  obtain ⟨p,hp,e⟩ := predicate enc f h
  let r := fun i => ((l i).filter (f i)).map (enc i)
  have hr : Poly x (fun i => serialize (r i)) := by
    simpa only [r,List.filter_map,Function.comp_def,e] using filtered _ p hl hp
  let ys := fun i => r i ++ [enc i (d i)]
  have hy : Poly x (fun i => serialize (ys i)) := by
    have tail : Poly x (fun i => serialize [enc i (d i)]) :=
      concat (constant _ [true]) (pair hd (constant _ [false]))
    simp only [ys,ProjectedCensusFV2ListScan.codec,data,List.flatMap_append,List.append_assoc]
    simpa only [ProjectedCensusFV2ListScan.codec,data] using concat (strip _ hr) tail
  have lt (i : α) : 0 < (ys i).length := by simp [ys]
  have eq (i : α) : (ys i)[0]'(lt i) = enc i (((l i).find? (f i)).getD (d i)) := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem (lt i),← List.head?_eq_getElem?]
    simp only [ys,r,List.head?_append,List.head?_map,List.head?_filter]
    cases (l i).find? (f i) <;> rfl
  simpa only [eq] using thenRun (concat (constant _ (encodeNat 0)) hy)
    (ProjectedCensusFV2ListAccess.get ys (fun _ => 0) lt)

end ProjectedCensusFV2EveryTime

#print axioms ProjectedCensusFV2EveryTime.every
#print axioms ProjectedCensusFV2EveryTime.every_eq
#print axioms ProjectedCensusFV2EveryTime.check
#print axioms ProjectedCensusFV2EveryTime.range
#print axioms ProjectedCensusFV2EveryTime.inputs
#print axioms ProjectedCensusFV2EveryTime.predicate
#print axioms ProjectedCensusFV2EveryTime.all
#print axioms ProjectedCensusFV2EveryTime.choose
