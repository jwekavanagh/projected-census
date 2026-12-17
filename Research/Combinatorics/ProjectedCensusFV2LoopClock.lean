module
public import Research.Combinatorics.ProjectedCensusFV2LoopIO

@[expose] public section
namespace ProjectedCensusFV2LoopClock
open ProjectedCensusFV2Transducer ProjectedCensusFV2WireCodec
open ProjectedCensusFV2Splice
open ProjectedCensusFV2Repeat
open ProjectedCensusFV2SpliceSteps (hold emit)
variable {q k : ℕ} (M : Table q k)
open ProjectedCensusFV8C (encodeNat)

open ProjectedCensusFV2LoopIO ProjectedCensusFV2Iterations

theorem finish (x : Word) :
    run (repeatTable M) (x.length+1) (ready q k x []) =
      config q 4 (loaded k []) [] [] x.reverse := by
  have e : tick (repeatTable M) (ready q k x []) =
      some (config q 4 (loaded k x) [] [] []) := by
    simp only [tick,ready,config,ctrl,ProjectedCensusFV2Repeat.control,counter,tapes,
      merge_mid,List.head?_nil,Option.map_some,Function.comp_apply,hold]
    rfl
  rw [run,e]
  simpa only [List.append_nil] using output M x []

def cost (n T B : ℕ) := n+1+n*(B+4*T+4)+(B+1)

theorem loop (n T B : ℕ) (s : ℕ → Word)
    (b : ∀ i ≤ n, (s i).length ≤ B)
    (h : ∀ i < n, Halted M T (s i) ∧ result M T (s i) = s (i+1))
    (u : ℕ) (hu : cost n T B ≤ u) :
    Halted (repeatTable M) u (encodeNat n ++ s 0) ∧
    result (repeatTable M) u (encodeNat n ++ s 0) = s n := by
  obtain ⟨i,hi,eq⟩ := cycles M n T B s b h
  let v := n+1+i+((s n).length+1)
  have e : run (repeatTable M) v (start (encodeNat n ++ s 0)) =
      config q 4 (loaded k []) [] [] (s n).reverse := by
    unfold v
    rw [run_add,run_add _ (n+1) i,← initial,read_count,List.append_nil,eq,finish]
  have stop : Halted (repeatTable M) v (encodeNat n ++ s 0) := by
    rw [Halted,e,tick,config,ctrl]
    simp only [ProjectedCensusFV2Repeat.control,work,tapes,merge_left,loaded,ite_true]
    rfl
  have vl : v ≤ u := by
    unfold cost at hu
    unfold v
    have := b n le_rfl
    omega
  obtain ⟨ok,r⟩ := stable _ _ _ _ stop vl
  exact ⟨ok,r.trans (by rw [result,e]; exact List.reverse_reverse _)⟩
end ProjectedCensusFV2LoopClock

#print axioms ProjectedCensusFV2LoopClock.finish
#print axioms ProjectedCensusFV2LoopClock.cost
#print axioms ProjectedCensusFV2LoopClock.loop
