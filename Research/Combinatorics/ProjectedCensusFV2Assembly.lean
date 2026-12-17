module
public import Research.Combinatorics.ProjectedCensusFV2Assessment

/-! Search using the fixed evaluator for candidate verification. Partial
accounting includes evaluator and oracle clocks and transfers. It does
not include internal input generation or all local operations. -/
@[expose] public section
namespace ProjectedCensusFV2Assembly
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
open ProjectedCensusFV2C (searchLoop)
open ProjectedCensusFV2Assessment (traceCost)
open ProjectedCensusFV2Batches (batchStep batch_eq)
open ProjectedCensusFV2Charges (plus)
open ProjectedCensusFV2Nested (amount)

def recover (f : Word → Word) (x : Word) : Option Word :=
  if hm : 1 < budget x then
    (checked x).bind fun v => searchLoop (batchStep f _ hm) (v.n+1) v
  else none

theorem equivalent (f : Word → Word) (x : Word) :
    recover f x = (solve f x).1 := by
  rw [solve_eq]
  simp only [recover,batch_eq,ProjectedCensusFV2Cache.cached_eq,
    ProjectedCensusFV2Uniform.search,reconstruct]
  rfl

def Witnessed (f : Word → Word) :=
  ∀ x, (∀ w, recover f x = some w → ValidWitness x w ∧ w.length ≤ x.length) ∧
    (recover f x = none ↔ ¬ SAT x)

variable {Q K : ℕ} (M : Table Q K)

theorem enumerator (a A : ℕ) (ha : 1 ≤ a) (h : Enumerates M a A) :
    let f := algorithm M a A
    Witnessed f ∧ ∃ U, ∀ x,
      ProjectedCensusFV2Charges.total M a A (solve f x).2 + traceCost (adapt f) x ≤
        clock a U x.length := by
  intro f
  have reply := reply_bound f a A (writes M a A)
  obtain ⟨V,cost⟩ := ProjectedCensusFV2Assessment.bounded _ a _ ha reply
  refine ⟨?_,ProjectedCensusFV2Oracle.originalClock a A + V + 1,fun x => ?_⟩
  · intro x
    rw [equivalent,solve_eq]
    exact (ProjectedCensusFV2Transducer.search M a A ha h).2.2 x
  · exact (Nat.add_le_add (ProjectedCensusFV2Oracle.bill M a A ha x).1 (cost x)).trans (plus _ _ _ _)

def Combined (a C : ℕ) (P : Plan) :=
  let E := listed M C P
  Covers E ∧ NoFallback E ∧ Witnessed (serializeAlgorithm E) ∧
    ∃ U, ∀ x, amount M C P x + traceCost E x ≤ clock a U x.length

theorem comparator_search (A a B C : ℕ) (P : Plan) (ha : 1 ≤ a) (hc : Costed M C)
    (hp : Fits P A a B) (hg : Good M C P) :
    Combined M a C P := by
  obtain ⟨no,cov,ok⟩ := ProjectedCensusFV2Nested.compose M A a B C P ha hc hp hg
  have reply := ProjectedCensusFV2DirectBounds.replies a A B P.length (answers M C P)
    (fun s => (hp s).1.1) (fun s => (hp s).1.2)
  change ReplyBound (toCNF (direct M C P)) _ _ at reply
  rw [← listed_eq M A a B C _ hp] at reply
  obtain ⟨V,cost⟩ := ProjectedCensusFV2Assessment.bounded _ a _ ha reply
  refine ⟨cov,no,?_,ProjectedCensusFV2Nested.exponentBound A a B C + V + 1,fun x => ?_⟩
  · intro x
    rw [equivalent]
    exact ⟨(ok x).1,(ok x).2.1⟩
  · exact (Nat.add_le_add (ok x).2.2 (cost x)).trans (plus _ _ _ _)

theorem threshold (g : ℕ → ℕ) (A a C : ℕ) (ha : 1 ≤ a) (hc : Costed M C)
    (growth : ∀ n, g n ≤ A*bits n^a)
    (ok : Threshold g (fun i v => v i) (answer (comparator M C))) :
    Combined M a C (thresholdPlan A a) := by
  obtain ⟨hp,hg⟩ := threshold_spec M g A a C growth ok
  exact comparator_search M A a 0 C _ ha hc hp hg

theorem exact_arity (k : ℕ → ℕ) (A a C N : ℕ) (ha : 1 ≤ a) (hc : Costed M C)
    (growth : ∀ H ≥ N, 1 ≤ k H ∧ k H ≤ A*bits H^a)
    (ok : ∀ H ≥ N, ExactAt H (k H) (fun i v => v i) (answer (comparator M C))) :
    ∃ B ≥ N, Combined M a C (exactPlan k B) := by
  obtain ⟨B,le,hp,hg⟩ := exact_spec M k A a C N growth ok
  exact ⟨B,le,comparator_search M A a B C _ ha hc hp hg⟩

end ProjectedCensusFV2Assembly

#print axioms ProjectedCensusFV2Assembly.recover
#print axioms ProjectedCensusFV2Assembly.equivalent
#print axioms ProjectedCensusFV2Assembly.Witnessed
#print axioms ProjectedCensusFV2Assembly.enumerator
#print axioms ProjectedCensusFV2Assembly.Combined
#print axioms ProjectedCensusFV2Assembly.comparator_search
#print axioms ProjectedCensusFV2Assembly.threshold
#print axioms ProjectedCensusFV2Assembly.exact_arity
