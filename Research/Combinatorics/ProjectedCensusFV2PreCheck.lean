module
public import Research.Combinatorics.ProjectedCensusFV2UnaryEq

public import Research.Combinatorics.ProjectedCensusFV2BinaryEval
@[expose] public section
namespace ProjectedCensusFV2PreCheck
open ProjectedCensusFV2Triple ProjectedCensusFV2WireCodec ProjectedCensusFV2Time
open ProjectedCensusFV2Transducer
open ProjectedCensusFV2Envelope (Bound num input entry)
open ProjectedCensusFV2PolyLoop
open ProjectedCensusFV8C (encodeNat)
open ProjectedCensusFV8F (msbValue)
open ProjectedCensusFV2Stream (scan)
open ProjectedCensusFV2PairPoly
open ProjectedCensusFV8G (word word_length word_value)
variable {α : Type} {x : α → Word}
open ProjectedCensusFV2UnaryParts (pieces)
open ProjectedCensusFV2SkipBits (plus)

open ProjectedCensusFV8G (Verifier acceptB acceptB_spec Accept)
open ProjectedCensusFV2BinaryEval (request runEval)
open ProjectedCensusFV2UnaryMath (length)

theorem check (s : α → Verifier) (d : α → ℕ) (w : α → Word) :
    Poly (fun i => request (s i) (d i) (w i)) (fun i => [acceptB (s i).n (s i).o (s i).gs (w i)]) := by
  let code := fun i => encode (s i) (d i)
  have hn := (ProjectedCensusFV2CircuitHeader.header s d (first code w)).1
  have hw := thenRun (second code w) (length w)
  let b := fun i => decide ((w i).length = (s i).n)
  apply ProjectedCensusFV2UnaryEq.branch b (ProjectedCensusFV2UnaryEq.equal _ _ hw hn)
  · exact runEval (α := {a : α // b a = true}) (fun i => s i.val) (fun i => d i.val) (fun i => w i.val)
      (fun i => of_decide_eq_true i.property)
  · have e (i : {a // b a = false}) : acceptB (s i.val).n (s i.val).o (s i.val).gs (w i.val) = false := by
      have ne : (w i.val).length ≠ (s i.val).n := of_decide_eq_false i.property
      simp [acceptB,ne]
    simp only [e]
    exact constant _ _

theorem checker :
    ∃ V, Time 1 V ∧ ∀ (s : Verifier) (d : ℕ) (p z : Word),
      V (entry (request s d p) ++ z) = [true] ↔ Accept s.n s.o s.gs (p ++ z) := by
  let I := Verifier × ℕ × Word × Word
  let f : I → Word := fun i => request i.1 i.2.1 i.2.2.1
  let y : I → Word := fun i => i.2.2.2
  have a := carry (ident f) y
  simp only [f,request,List.append_assoc] at a
  have b := check (α := I) (fun i => i.1) (fun i => i.2.1) (fun i => i.2.2.1 ++ i.2.2.2)
  obtain ⟨V,hV,e⟩ := ProjectedCensusFV2Totalize.extend (thenRun a b)
  refine ⟨V,hV,fun s d p z => ?_⟩
  have r : V (entry (request s d p) ++ z) = [acceptB s.n s.o s.gs (p ++ z)] :=
    e (s,d,p,z)
  simp only [r,List.cons.injEq,and_true,acceptB_spec]

end ProjectedCensusFV2PreCheck

#print axioms ProjectedCensusFV2PreCheck.check
#print axioms ProjectedCensusFV2PreCheck.checker
