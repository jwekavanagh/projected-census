module
public import Research.Combinatorics.ProjectedCensusFV2ReverseTrace
public import Research.Combinatorics.ProjectedCensusFV2FormulaCompiler

@[expose] public section
namespace ProjectedCensusFV2CanonicalTrace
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
open ProjectedCensusFV2Masks (SAT indexed formula_roundtrip)
open ProjectedCensusFV2Original (initial_bound budget checked verifier ValidWitness witness_sat reconstruct)
open ProjectedCensusFV2WireAPI (adapt)
open ProjectedCensusFV2EnumerationCall (padding ready)
open ProjectedCensusFV2PadMachine (padded consume)
open ProjectedCensusFV2PaddedEval (pad recover)
open ProjectedCensusFV2FirstWitness (resultCode)
open ProjectedCensusFV2Uniform (search)
open ProjectedCensusFV8D (CNF)
open ProjectedCensusFV8D (encodeCNF)
variable {q k a A : ℕ} {M : Table q k}

def solve (M : Table q k) (a A : ℕ) := search (adapt (algorithm M a A))

theorem canonical (hM : Enumerates M a A) (ha : 1 ≤ a) (n : α → ℕ) (cs : α → CNF)
    (idx : ∀ i, indexed (n i) (cs i)) :
    let x := fun i => encodeCNF (n i) (cs i)
    Poly (pad x a (padding a A)) (fun i => resultCode (solve M a A (x i))) := by
  intro x
  let v := fun i => verifier (n i) (cs i) (idx i)
  have hm (i : α) : 1 < budget (x i) := by
    simp [budget,x,encodeCNF,encodeNat]
  have t : ProjectedCensusFV2TraceProgram.Start (pad x a (padding a A))
      (fun i => budget (x i)) a A v := by
    refine ⟨ready _ _ _,ProjectedCensusFV2FormulaCompiler.initial (recover x _ _) idx,?_,
      fun i => (initial_bound _ _ (idx i)).2⟩
    intro i
    apply (initial_bound _ _ (idx i)).1.trans
    change (x i).length ≤ budget (x i)
    unfold budget
    omega
  have e (i : α) : checked (x i) = some (v i) := by
    simp [x,v,checked,formula_roundtrip,idx]
  simp only [solve,ProjectedCensusFV2Uniform.search,hm,dite_true,reconstruct,e]
  exact ProjectedCensusFV2ReverseTrace.time hM ha t hm

end ProjectedCensusFV2CanonicalTrace

#print axioms ProjectedCensusFV2CanonicalTrace.solve
#print axioms ProjectedCensusFV2CanonicalTrace.canonical
