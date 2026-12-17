module
public import Research.Combinatorics.ProjectedCensusFV2Cache

/-! Instrumented witness reconstruction. The log records the actual
batches requested before early termination, including multiplicities. -/
@[expose] public section
namespace ProjectedCensusFV2Logged
open ProjectedCensusFV8 ProjectedCensusFV8B ProjectedCensusFV8D
open ProjectedCensusFV8E ProjectedCensusFV8F ProjectedCensusFV8G
open ProjectedCensusFV2Envelope ProjectedCensusFV2Original ProjectedCensusFV2Inverse
open ProjectedCensusFV2Uniform ProjectedCensusFV2Bounded ProjectedCensusFV2Fallback
open ProjectedCensusFV2WireAPI ProjectedCensusFV2WireBounds ProjectedCensusFV2WireCodec
open ProjectedCensusFV2Transducer
open ProjectedCensusFV2Requests ProjectedCensusFV2C ProjectedCensusFV2Cache

def loop (m : ℕ) (hm : 1 < m) (f : Word → Word) :
    ℕ → Verifier → Option Witness × List Request
  | 0,_ => (none,[])
  | n+1,s =>
    let rs := batch m hm s
    let ys := memo f rs
    match ProjectedCensusFV2Cache.next m hm (fetch ys) s with
    | .inl w => (w,rs)
    | .inr (t,g) =>
      let z := loop m hm f n t
      (z.1.map g,rs ++ z.2)

theorem loop_eq (m : ℕ) (hm : 1 < m) (f : Word → Word) (n : ℕ) (s : Verifier) :
    (loop m hm f n s).1 =
      searchLoop (ProjectedCensusFV2Cache.next m hm (toCNF (adapt f))) n s := by
  rw [← cached_eq]
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [loop,searchLoop]
    cases e : cached m hm f s with
    | inl w => unfold cached at e; simp [e]
    | inr p => obtain ⟨t,g⟩ := p; unfold cached at e; simp [e,ih]

theorem advance (m : ℕ) (hm : 1 < m) (v : Verifier) (f : Word → Word) (j : ℕ)
    (t : Verifier) (g : Witness → Witness)
    (e : cached m hm f (reached (toCNF (adapt f)) m hm v j) = .inr (t,g)) :
    reached (toCNF (adapt f)) m hm v (j+1) = t := by
  rw [cached_eq] at e
  have h := congrArg eraseStep e
  unfold ProjectedCensusFV2Cache.next at h
  erw [erase_boundedWitnessStep] at h
  unfold reached at *
  rw [traceState]
  rw [h]
  rfl

theorem prefix_log (m : ℕ) (hm : 1 < m) (v : Verifier) (f : Word → Word) (n j : ℕ) :
    let state := reached (toCNF (adapt f)) m hm v
    ∃ tail, (List.range' j n).flatMap (fun i => batch m hm (state i)) =
      (loop m hm f n (state j)).2 ++ tail := by
  intro state
  induction n generalizing j with
  | zero => exact ⟨[],rfl⟩
  | succ n ih =>
    rw [List.range'_succ,List.flatMap_cons,loop]
    cases e : cached m hm f (state j) with
    | inl w =>
      unfold cached at e
      exact ⟨(List.range' (j+1) n).flatMap (fun i => batch m hm (state i)),by simp [e]⟩
    | inr p =>
      obtain ⟨t,g⟩ := p
      have eq : state (j+1) = t := advance m hm v f j t g e
      obtain ⟨tail,ht⟩ := ih (j+1)
      unfold cached at e
      exact ⟨tail,by rw [ht,eq]; simp [e]⟩

def solve (f : Word → Word) (x : Word) : Option Witness × List Request :=
  if hm : 1 < budget x then
    match checked x with
    | none => (none,[])
    | some v => loop (budget x) hm f (v.n+1) v
  else (none,[])

theorem solve_eq (f : Word → Word) (x : Word) :
    (solve f x).1 = ProjectedCensusFV2Uniform.search (adapt f) x := by
  unfold solve ProjectedCensusFV2Uniform.search
  split
  · unfold reconstruct
    cases checked x with
    | none => rfl
    | some v => exact loop_eq _ _ _ _ _
  · rfl

theorem contained (m : ℕ) (hm : 1 < m) (v : Verifier) (f : Word → Word) (hn : v.n ≤ m) :
    ∃ tail, requests m hm v (toCNF (adapt f)) = (loop m hm f (v.n+1) v).2 ++ tail := by
  obtain ⟨tail,h⟩ := prefix_log m hm v f (v.n+1) 0
  unfold requests
  rw [show m+1 = v.n+1+(m-v.n) by omega,List.range_add,List.flatMap_append]
  rw [← List.range_eq_range'] at h
  rw [h,List.append_assoc]
  exact ⟨_,rfl⟩

end ProjectedCensusFV2Logged

#print axioms ProjectedCensusFV2Logged.loop
#print axioms ProjectedCensusFV2Logged.loop_eq
#print axioms ProjectedCensusFV2Logged.advance
#print axioms ProjectedCensusFV2Logged.prefix_log
#print axioms ProjectedCensusFV2Logged.solve
#print axioms ProjectedCensusFV2Logged.solve_eq
#print axioms ProjectedCensusFV2Logged.contained
