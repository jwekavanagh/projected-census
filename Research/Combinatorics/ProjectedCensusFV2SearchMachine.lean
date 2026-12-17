module
public import Research.Combinatorics.ProjectedCensusFV2CanonicalTrace
public import Research.Combinatorics.ProjectedCensusFV2SATinNP

@[expose] public section
namespace ProjectedCensusFV2SearchMachine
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

open ProjectedCensusFV2CanonicalTrace (solve canonical)
open ProjectedCensusFV2SATinNP (verified polynomial_time)
open ProjectedCensusFV2WordOps (conditional)

theorem spec (hM : Enumerates M a A) (ha : 1 ≤ a) (x : Word) :
    (∀ w, solve M a A x = some w → ValidWitness x w ∧ w.length ≤ x.length) ∧
    (solve M a A x = none ↔ ¬ SAT x) :=
  (ProjectedCensusFV2Transducer.search M a A ha hM).2.2 x

theorem time (hM : Enumerates M a A) (ha : 1 ≤ a) :
    Time a (fun x => resultCode (solve M a A x)) := by
  let F := Σ n : ℕ, {cs : CNF // indexed n cs}
  obtain ⟨f,hf,eq⟩ := ProjectedCensusFV2Totalize.extend
    (canonical hM ha (fun i : F => i.1) (fun i => i.2.val) (fun i => i.2.property))
  let p := padded a (padding a A)
  let w := fun x => (f (p x)).tail
  have hw : Poly p w := thenRun (applyTime p hf) (ProjectedCensusFV2SkipBits.tail _)
  let valid := fun x => ProjectedCensusFV2SATinNP.verifier (entry x ++ w x)
  have hv : Poly p valid := thenRun (pair (recover id a (padding a A)) hw)
    (applyTime _ polynomial_time)
  have t := thenRun (pair hv (constant p [true])) (ProjectedCensusFV2WordTest.eq valid _)
  have u := conditional t (concat (constant p [true]) hw) (constant p [])
  have e (x : Word) : (if decide (valid x = [true]) then [true] ++ w x else []) =
      resultCode (solve M a A x) := by
    cases h : solve M a A x with
    | none =>
      have ne : valid x ≠ [true] := fun g => (spec hM ha x).2.mp h
        (witness_sat x _ ((verified _ _).mp g))
      simp [ne,resultCode]
    | some z =>
      have hz := ((spec hM ha x).1 z h).1
      have ew : w x = z := by
        obtain ⟨n,cs,rfl,idx,_⟩ := hz
        have ef : f (p (encodeCNF n cs)) = resultCode (solve M a A (encodeCNF n cs)) :=
          eq ⟨n,cs,idx⟩
        unfold w
        rw [ef,h]
        rfl
      have ev : valid x = [true] := (verified x (w x)).mpr (ew.symm ▸ hz)
      simp [ev,ew,resultCode]
  apply consume (ProjectedCensusFV2PadMachine.time a (padding a A) ha)
  simpa only [e] using u

end ProjectedCensusFV2SearchMachine

#print axioms ProjectedCensusFV2SearchMachine.spec
#print axioms ProjectedCensusFV2SearchMachine.time
