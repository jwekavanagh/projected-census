module
public import Research.Combinatorics.ProjectedCensusFV2ForcedMachine

@[expose] public section
namespace ProjectedCensusFV2SideCircuit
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

open ProjectedCensusFV8G (Verifier acceptB Accept acceptB_spec)
open ProjectedCensusFV2UnaryMath (mul power)
variable {m t j : α → ℕ} {u : α → Word}
open ProjectedCensusFV8 (wellFormed_append run run_append run_length readWire)
open ProjectedCensusFV8C (Expr eval bounded compile size andE orE compile_length compile_eval
  compile_valid eval_congr eval_and run_preserves size_pos bounded_mono)
open ProjectedCensusFV2ForcedBits (Batch Side Fits packet stream Forced)
open ProjectedCensusFV2Short (Group Live)
open ProjectedCensusFV2Predicate (select select_spec matchExpr)
open ProjectedCensusFV2ShortenTime (program fields)
open ProjectedCensusFV2ExpressionTime (ET combine variableTime literal)
open ProjectedCensusFV2ConvolutionTime (diff)
variable {s : α → Verifier} {e : α → Expr} {G : α → Group} {n d : α → ℕ}

def guardExpr (s : Verifier) (e : Expr) := andE (.input s.o) e

theorem legal (s : Verifier) (e : Expr) (h : bounded s.n e) :
    bounded (s.n+s.gs.length) (guardExpr s e) :=
  ⟨s.ho,bounded_mono _ h (Nat.le_add_right _ _)⟩

def extend (s : Verifier) (e : Expr) (h : bounded s.n e) : Verifier where
  n := s.n
  gs := s.gs ++ compile (s.n+s.gs.length) (guardExpr s e)
  o := s.n+s.gs.length+size (guardExpr s e)-1
  hw := (wellFormed_append _ _ _).mpr ⟨s.hw,compile_valid _ _ (legal s e h)⟩
  ho := by
    rw [List.length_append,compile_length]
    have := size_pos (guardExpr s e)
    omega

theorem spec (s : Verifier) (e : Expr) (h : bounded s.n e) (w : Word) :
    let v := extend s e h
    Accept v.n v.o v.gs w ↔ Accept s.n s.o s.gs w ∧ eval (readWire w) e = true := by
  have eq (len : w.length = s.n) :
      readWire (run w (extend s e h).gs) (extend s e h).o =
        (readWire (run w s.gs) s.o && eval (readWire w) e) := by
    have l : (run w s.gs).length = s.n+s.gs.length := by rw [run_length,len]
    have a := compile_eval (run w s.gs) (guardExpr s e) (l.symm ▸ legal s e h)
    rw [l,compile_length] at a
    simp only [extend,run_append,a]
    simp only [guardExpr,eval_and,eval]
    rw [eval_congr e s.n _ (readWire w) h (fun j hj => run_preserves w s.gs j (by omega))]
  change w.length = s.n ∧ _ ↔ _
  constructor
  · rintro ⟨l,a⟩
    rw [eq l,Bool.and_eq_true] at a
    exact ⟨⟨l,a.1⟩,a.2⟩
  · rintro ⟨⟨l,a⟩,b⟩
    exact ⟨l,by rw [eq l,a,b]; rfl⟩

theorem time (hs : Poly x (fun i => program (s i))) (he : ET x e)
    (h : ∀ i, bounded (s i).n (e i)) :
    Poly x (fun i => program (extend (s i) (e i) (h i))) := by
  obtain ⟨hn,ho,hg,hp⟩ := fields hs
  have t : ET x (fun i => guardExpr (s i) (e i)) :=
    combine false false false true (variableTime ho) he
  have b := plus _ _ hn hg
  simp only [program,extend,List.length_append,compile_length,
    ProjectedCensusFV2GatePop.tape,List.flatMap_append]
  exact concat hn (concat (diff (plus _ _ b t.1) (n := fun _ => 1) (constant _ _))
    (concat (plus _ _ hg t.1) (concat hp (t.2 id (ident x) b))))

end ProjectedCensusFV2SideCircuit

#print axioms ProjectedCensusFV2SideCircuit.guardExpr
#print axioms ProjectedCensusFV2SideCircuit.legal
#print axioms ProjectedCensusFV2SideCircuit.extend
#print axioms ProjectedCensusFV2SideCircuit.spec
#print axioms ProjectedCensusFV2SideCircuit.time
