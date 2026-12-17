module
public import Research.Combinatorics.ProjectedCensusFV2PrefixBuild

@[expose] public section
namespace ProjectedCensusFV2PolyEnumerator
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
open ProjectedCensusFV8G (Verifier Accept)
open ProjectedCensusFV2BinaryEval (request)
open ProjectedCensusFV2Masks (feasible)

open ProjectedCensusFV2Envelope (serialize reply_roundtrip reply_count)
open ProjectedCensusFV2PrefixBuild (build live compute)
open ProjectedCensusFV2PrefixDecision (Correct decision)
open ProjectedCensusFV2WireAPI (readReply)

def answer (D : Word → Bool) (s : Verifier) (d : ℕ) :=
  if D (request s d []) then [build D s d d] else []

theorem produce (D : Word → Bool) (t : Time 1 (fun x => [D x]))
    (s : α → Verifier) (d : α → ℕ) :
    Poly (fun i => encode (s i) (d i)) (fun i => serialize (answer D (s i) (d i))) := by
  let src := fun i => encode (s i) (d i)
  let b := fun i => D (request (s i) (d i) [])
  have hb : Poly src (fun i => [b i]) := thenRun (pair (ident src) (constant _ [])) (applyTime _ t)
  apply ProjectedCensusFV2UnaryEq.branch b hb
  · let I := {a : α // b a = true}
    have pos (i : I) : answer D (s i.val) (d i.val) = [build D (s i.val) (d i.val) (d i.val)] :=
      ite_eq_left i.property
    simp only [pos,serialize]
    have c := reindex (compute D t s d) (fun i : I => i.val)
    exact concat (constant _ [true]) (concat (thenRun c (escape _)) (constant _ [false]))
  · have neg (i : {a : α // b a = false}) : answer D (s i.val) (d i.val) = [] :=
      ite_eq_right (by change b i.val ≠ true; rw [i.property]; decide)
    simp only [neg]
    exact constant _ _

def Exact (f : Word → Word) :=
  ∀ (s : Verifier) d, d ≤ s.n →
    (¬ (∃ w, Accept s.n s.o s.gs w) → f (encode s d) = serialize []) ∧
    ((∃ w, Accept s.n s.o s.gs w) → ∃ z, f (encode s d) = serialize [z] ∧ feasible s d z)

theorem exact_time (eq : P = NP) : ∃ f, Time 1 f ∧ Exact f := by
  obtain ⟨D,t,h⟩ := decision eq
  obtain ⟨f,u,e⟩ := ProjectedCensusFV2Totalize.extend
    (produce (α := Verifier × ℕ) D t Prod.fst Prod.snd)
  refine ⟨f,u,fun s d hd => ?_⟩
  have a : f (encode s d) = serialize (answer D s d) := e (s,d)
  have test : D (request s d []) = true ↔ ∃ w, Accept s.n s.o s.gs w := by
    rw [h]
    exact ⟨fun ⟨w,hw,_⟩ => ⟨w,hw⟩,fun ⟨w,hw⟩ => ⟨w,hw,rfl⟩⟩
  rw [a,answer]
  exact ⟨fun no => by rw [ite_eq_right (mt test.mp no)],fun yes =>
    ⟨_,by rw [ite_eq_left (test.mpr yes)],live D s d h d hd yes⟩⟩

theorem principal (eq : P = NP) :
    ∃ q k A, ∃ M : Table q k, Enumerates M 1 A ∧ Exact (algorithm M 1 A) := by
  obtain ⟨f,⟨A,q,k,M,h⟩,e⟩ := exact_time eq
  have ea : algorithm M 1 A = f := funext fun x => (h x).2
  refine ⟨q,k,A,M,⟨fun s d _ => (h _).1,?_⟩,ea.symm ▸ e⟩
  rw [ea]
  intro s d hd z hz unique
  obtain ⟨w,hw,_⟩ := hz
  obtain ⟨v,r,hv⟩ := (e s d hd).2 ⟨w,hw⟩
  rw [r,unique v hv]
  simp [readReply,reply_roundtrip _ _ (reply_count _)]

end ProjectedCensusFV2PolyEnumerator

#print axioms ProjectedCensusFV2PolyEnumerator.answer
#print axioms ProjectedCensusFV2PolyEnumerator.produce
#print axioms ProjectedCensusFV2PolyEnumerator.Exact
#print axioms ProjectedCensusFV2PolyEnumerator.exact_time
#print axioms ProjectedCensusFV2PolyEnumerator.principal
