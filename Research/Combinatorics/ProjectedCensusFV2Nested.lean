module
public import Research.Combinatorics.ProjectedCensusFV2Playback

/-! Flatten the actual outer log and charge the inner comparator schedules
in terms of the original SAT input. -/
@[expose] public section
namespace ProjectedCensusFV2Nested
open ProjectedCensusFV2Envelope ProjectedCensusFV2WireCodec ProjectedCensusFV2Transducer
open ProjectedCensusFV2Masks ProjectedCensusFV2Bridge ProjectedCensusFV2DirectBounds
open ProjectedCensusFV2TupleClock
open ProjectedCensusFV2Explicit ProjectedCensusFV2Projection ProjectedCensusFV8G
open ProjectedCensusFV2Original ProjectedCensusFV2WireAPI
open ProjectedCensusFV2Fallback ProjectedCensusFV2Uniform ProjectedCensusFV2WireBounds
open ProjectedCensusFV2Plan ProjectedCensusFV2Exact
open ProjectedCensusFV2PrefixCost (counted counts)
open ProjectedCensusFV2Calls ProjectedCensusFV2Playback ProjectedCensusFV2Logged
open ProjectedCensusFV2Requests
open ProjectedCensusFV2ComparatorCost (rate times)
open ProjectedCensusFV2Charges (power dyadic)

theorem log_spec (f : Word → Word) (x : Word) :
    (solve f x).2.length ≤ calls.val (budget x) ∧
      ∀ r ∈ (solve f x).2, (ask r).length ≤ wireSize.val (budget x) := by
  unfold solve
  split
  · rename_i hm
    cases hv : checked x with
    | none => simp
    | some v =>
      obtain ⟨hn,hg,_⟩ := checked_sound x v hv
      have le : v.n ≤ budget x := by unfold budget; omega
      obtain ⟨tail,e⟩ := contained _ hm v f le
      obtain ⟨count,size⟩ := size_spec _ hm v (toCNF (adapt f)) le hg
      rw [e,List.length_append] at count
      rw [e] at size
      exact ⟨(Nat.le_add_right _ _).trans count,fun r hr => size r (List.mem_append_left _ hr)⟩
  · simp

theorem solve_serialized (E : CircuitList) (x : Word) :
    (solve (serializeAlgorithm E) x).1 = ProjectedCensusFV2Uniform.search E x := by
  have eq : toCNF (adapt (serializeAlgorithm E)) = toCNF E := by
    funext cs d
    exact adapt_serialize E _ d (extent_spec cs d).1
  rw [solve_eq]
  simp only [ProjectedCensusFV2Uniform.search,reconstruct,eq]

variable {Q K : ℕ} (M : Table Q K)

def execute (C : ℕ) (P : Plan) := solve (serializeAlgorithm (listed M C P))

def charge (C : ℕ) (P : Plan) (r : Request) :=
  work M C P (compiled r.1 r.2) r.2

def amount (C : ℕ) (P : Plan) (x : Word) :=
  ((execute M C P x).2.map (charge M C P)).sum

def exponentBound (A a B C : ℕ) :=
  exponent a (power calls + exponent a (rate A a B C) wireSize) (4*input+1)

theorem total (A a B C : ℕ) (P : Plan) (ha : 1 ≤ a) (hc : Costed M C)
    (hp : Fits P A a B) (x : Word) :
    amount M C P x ≤ clock a (exponentBound A a B C) x.length := by
  let m := budget x
  obtain ⟨count,size⟩ := log_spec (serializeAlgorithm (listed M C P)) x
  let t := exponent a (rate A a B C) wireSize
  have each (r : Request) (hr : r ∈ (execute M C P x).2) :
      charge M C P r ≤ clock a t m :=
    (work_bound M A a B C P ha hc hp (compiled r.1 r.2) r.2 (extent_spec r.1 r.2).1).trans
      (clock_transfer _ _ _ _ _ (size r hr))
  apply (sum_bound _ _ _ each).trans
  apply le_trans _ (clock_transfer a (power calls + t) (4*input+1) x.length m le_rfl)
  rw [← times]
  exact Nat.mul_le_mul_right _ (count.trans (dyadic calls m a ha))

def Guarantee (A a B C : ℕ) (P : Plan) :=
  NoFallback (listed M C P) ∧ Covers (listed M C P) ∧
  ∀ x : Word,
    (∀ w, (execute M C P x).1 = some w → ValidWitness x w ∧ w.length ≤ x.length) ∧
    ((execute M C P x).1 = none ↔ ¬ SAT x) ∧
    amount M C P x ≤ clock a (exponentBound A a B C) x.length

theorem compose (A a B C : ℕ) (P : Plan) (ha : 1 ≤ a) (hc : Costed M C)
    (hp : Fits P A a B) (hg : Good M C P) :
    Guarantee M A a B C P := by
  have ok := correct M A a B C P ha hp hg
  rw [← listed_eq M A a B C P hp] at ok
  refine ⟨ok.2.1,ok.1,fun x => ?_⟩
  have e : (execute M C P x).1 = ProjectedCensusFV2Uniform.search (listed M C P) x :=
    solve_serialized _ _
  rw [e]
  exact ⟨(ok.2.2 x).1,(ok.2.2 x).2,total M A a B C P ha hc hp x⟩

theorem threshold (g : ℕ → ℕ) (A a C : ℕ) (ha : 1 ≤ a) (hc : Costed M C)
    (growth : ∀ n, g n ≤ A*bits n^a)
    (ok : Threshold g (fun i v => v i) (answer (comparator M C))) :
    Guarantee M A a 0 C (thresholdPlan A a) := by
  obtain ⟨hp,hg⟩ := threshold_spec M g A a C growth ok
  exact compose M A a 0 C _ ha hc hp hg

theorem exact_arity (k : ℕ → ℕ) (A a C N : ℕ) (ha : 1 ≤ a) (hc : Costed M C)
    (growth : ∀ H ≥ N, 1 ≤ k H ∧ k H ≤ A*bits H^a)
    (ok : ∀ H ≥ N, ExactAt H (k H) (fun i v => v i) (answer (comparator M C))) :
    ∃ B ≥ N, Guarantee M A a B C (exactPlan k B) := by
  obtain ⟨B,le,hp,hg⟩ := exact_spec M k A a C N growth ok
  exact ⟨B,le,compose M A a B C _ ha hc hp hg⟩

end ProjectedCensusFV2Nested

#print axioms ProjectedCensusFV2Nested.log_spec
#print axioms ProjectedCensusFV2Nested.solve_serialized
#print axioms ProjectedCensusFV2Nested.execute
#print axioms ProjectedCensusFV2Nested.charge
#print axioms ProjectedCensusFV2Nested.amount
#print axioms ProjectedCensusFV2Nested.exponentBound
#print axioms ProjectedCensusFV2Nested.total
#print axioms ProjectedCensusFV2Nested.Guarantee
#print axioms ProjectedCensusFV2Nested.compose
#print axioms ProjectedCensusFV2Nested.threshold
#print axioms ProjectedCensusFV2Nested.exact_arity
