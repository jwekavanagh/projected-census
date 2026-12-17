module
public import Research.Combinatorics.ProjectedCensusFV2Carry

@[expose] public section
namespace ProjectedCensusFV2Tail
open ProjectedCensusFV2Transducer ProjectedCensusFV2WireCodec
open ProjectedCensusFV2Time ProjectedCensusFV2Envelope

def live {q : ℕ} (i : Fin (q+1)) (x v : Word) : State q 0 := ⟨i,fun _ => x,v⟩

theorem start_live (q : ℕ) (x : Word) : start (q := q) (k := 0) x = live 0 x [] := by
  unfold start live
  congr 1
  funext i
  fin_cases i
  rfl

def discard : Table 1 0 := fun i top =>
  (top 0).map fun b => (1,fun _ => (none,none),if i = 0 then none else some b)

theorem stream (x v : Word) :
    run discard x.length (live 1 x v) = live 1 [] (x.reverse ++ v) := by
  induction x generalizing v with
  | nil => rfl
  | cons a x ih =>
    rw [List.length_cons,run,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (a::v)

theorem tail_time : Time 1 (fun x => x.tail) := by
  apply (polynomial _).mpr
  refine ⟨1,1,enlarge (fun n => n) _ _ ?_ (by intro n; simp)⟩
  refine ⟨1,0,discard,fun x => ?_⟩
  rw [Halted,result,start_live]
  cases x with
  | nil => exact ⟨rfl,rfl⟩
  | cons a x =>
    have e : run discard (a::x).length (live 0 (a::x) []) = live 1 [] (x.reverse ++ []) := by
      rw [List.length_cons,run]
      exact stream x []
    rw [e]
    exact ⟨rfl,by simp [live]⟩

def post : Table 5 0 := fun i top =>
  (top 0).map fun b =>
    if i = 0 then (if b then 2 else 1,fun _ => (none,none),none)
    else if i = 1 ∨ i = 2 then (3,fun _ => (some b,none),some (decide (i = 1)))
    else if i = 3 then (if b then 4 else 3,fun _ => (none,none),if b then some false else none)
    else if i = 4 then (if b then 5 else 3,fun _ => (none,none),none)
    else (4,fun _ => (none,none),none)

theorem rest_halts (x v : Word) (i : Fin 6) (hi : i = 3 ∨ i = 4 ∨ i = 5) :
    tick post (run post x.length (live i x v)) = none := by
  induction x generalizing i v with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,run]
    rcases hi with rfl|rfl|rfl
    · cases b
      · exact ih v 3 (by decide)
      · exact ih (false::v) 4 (by decide)
    · cases b
      · exact ih v 3 (by decide)
      · exact ih v 5 (by decide)
    · exact ih v 4 (by decide)

def finish (x : Word) := result post (x.length+1) x

theorem finish_time : Time 1 finish := by
  apply (polynomial _).mpr
  refine ⟨1,1,enlarge (fun n => n+1) _ _ ?_ (by intro n; simp)⟩
  refine ⟨5,0,post,fun x => ⟨?_,rfl⟩⟩
  rw [Halted,start_live]
  cases x with
  | nil => rfl
  | cons b x =>
    cases x with
    | nil => cases b <;> rfl
    | cons a x =>
      rw [List.length_cons,run]
      cases b
      · exact rest_halts (a::x) [true] 3 (by decide)
      · exact rest_halts (a::x) [false] 3 (by decide)

theorem skip (x y v : Word) :
    run post (entry x ++ y).length (live 4 (entry x ++ y) v) = run post y.length (live 3 y v) := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    rw [entry,List.cons_append,List.cons_append,List.length_cons,List.length_cons]
    exact ih

theorem zeros (xs : List Word) (v : Word) :
    (run post (serialize xs).length (live 3 (serialize xs) v)).rev.reverse =
      v.reverse ++ List.replicate xs.length false := by
  induction xs generalizing v with
  | nil => simp [serialize]; rfl
  | cons x xs ih =>
    rw [serialize,List.length_cons,run]
    change (run post (entry x ++ serialize xs).length
      (live 4 (entry x ++ serialize xs) (false::v))).rev.reverse = _
    rw [skip,ih]
    simp [List.replicate_succ]

theorem flip_bit (b : Bool) (xs : List Word) :
    finish (b::serialize xs) = (!b)::List.replicate xs.length false := by
  rw [finish,result,start_live,List.length_cons,run]
  have e : (serialize xs).length ≠ 0 := by cases xs <;> simp [serialize]
  have move (a : Bool) (s : Word) (h : s.length ≠ 0) :
      run post (s.length+1) (live (if a then 2 else 1) s []) =
      run post s.length (live 3 s [!a]) := by
    cases s with
    | nil => contradiction
    | cons v s => cases a <;> rfl
  change (run post ((serialize xs).length+1) (live (if b then 2 else 1) (serialize xs) [])).rev.reverse = _
  rw [move b _ e,zeros]
  rfl

end ProjectedCensusFV2Tail

#print axioms ProjectedCensusFV2Tail.live
#print axioms ProjectedCensusFV2Tail.start_live
#print axioms ProjectedCensusFV2Tail.discard
#print axioms ProjectedCensusFV2Tail.stream
#print axioms ProjectedCensusFV2Tail.tail_time
#print axioms ProjectedCensusFV2Tail.post
#print axioms ProjectedCensusFV2Tail.rest_halts
#print axioms ProjectedCensusFV2Tail.finish
#print axioms ProjectedCensusFV2Tail.finish_time
#print axioms ProjectedCensusFV2Tail.skip
#print axioms ProjectedCensusFV2Tail.zeros
#print axioms ProjectedCensusFV2Tail.flip_bit
