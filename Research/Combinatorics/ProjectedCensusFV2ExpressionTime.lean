module
public import Research.Combinatorics.ProjectedCensusFV2DecoderTable
public import Research.Combinatorics.ProjectedCensusFV2QueryTime

@[expose] public section
namespace ProjectedCensusFV2ExpressionTime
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
open ProjectedCensusFV8 (Gate)
open ProjectedCensusFV8D (encodeCNF encodeClauses encodeLits gateCNF gatesCNF circuitCNF)
open ProjectedCensusFV2Evaluator (gateCode)
open ProjectedCensusFV2SkipBits (tail drop)
open ProjectedCensusFV2GateFrame (take)
open ProjectedCensusFV2Dispatch (casesOnTag)
open ProjectedCensusFV8D (CNF Clause)
open ProjectedCensusFV2GatePop (Bin bin truth tape)

open ProjectedCensusFV8C (Row parityExpr rowExpr xorE compile_length)
open ProjectedCensusFV8C (size)
open ProjectedCensusFV2MaskTime (codes)
open ProjectedCensusFV2ConvolutionTime (diff)

open ProjectedCensusFV8C (Expr batch outputWires andE orE)
open ProjectedCensusFV2AffineWire (rows)
open ProjectedCensusFV2TupleQueries (listRange)
variable {e f : α → Expr} {n k : α → ℕ} {l : α → List Expr}

def ET (x : α → Word) (e : α → Expr) : Prop :=
  NatTime x (fun i => size (e i)) ∧
    ∀ {β : Type} (r : β → α) {y : β → Word} {n : β → ℕ}, Poly y (fun i => x (r i)) →
      NatTime y n → Poly y (fun i => tape (ProjectedCensusFV8C.compile (n i) (e (r i))))

theorem move (h : ET x e) {β : Type} (r : β → α) {y : β → Word}
    (hy : Poly y (fun i => x (r i))) : ET y (fun i => e (r i)) := by
  refine ⟨thenRun hy (reindex h.1 r),?_⟩
  intro γ s z k hz hk
  exact h.2 (fun i => r (s i)) (thenRun hz (reindex hy s)) hk

theorem literal {b : α → Bool} (hb : BitTime x b) : ET x (fun i => .const (b i)) := by
  refine ⟨constant _ (encodeNat 1),?_⟩
  intro β r y k hy _
  change Poly y (fun i => [true,false] ++ [b (r i)])
  exact concat (constant _ [true,false]) (thenRun hy (reindex hb r))

theorem variableTime (hn : NatTime x n) : ET x (fun i => .input (n i)) := by
  refine ⟨constant _ (encodeNat 1),?_⟩
  intro β r y k hy _
  have u := thenRun hy (reindex hn r)
  simp only [ProjectedCensusFV8C.compile,tape,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  exact concat (constant _ [true,true]) (concat (concat u u) (constant _ [false,false,true,true]))

theorem combine (a b c d : Bool) (he : ET x e) (hf : ET x f) :
    ET x (fun i => .bin a b c d (e i) (f i)) := by
  refine ⟨plus _ (fun _ => 1) (plus _ _ he.1 hf.1) (constant _ _),?_⟩
  intro β r y k hy hk
  have t : NatTime y (fun _ => 1) := constant _ _
  have left := plus _ _ hk (thenRun hy (reindex he.1 r))
  have right := plus _ _ left (thenRun hy (reindex hf.1 r))
  simp only [ProjectedCensusFV8C.compile,compile_length,tape,List.flatMap_append,
    List.flatMap_cons,List.flatMap_nil,List.append_nil]
  exact concat (concat (he.2 r hy hk) (hf.2 r hy left))
    (concat (constant _ [true,true]) (concat (concat (diff left t) (diff right t))
      (constant _ [a,b,c,d])))

theorem affine {v : α → Row} (h : Poly x (fun i => ProjectedCensusFV2AffineWire.code (v i))) :
    ET x (fun i => rowExpr (v i)) := by
  obtain ⟨b,w⟩ := ProjectedCensusFV2AffineWire.fieldsTime h
  refine ⟨ProjectedCensusFV2QueryTime.length (r := v) w,?_⟩
  intro β r y k hy hk
  exact ProjectedCensusFV2QueryTime.rowTime (r := fun i => v (r i))
    hk (thenRun hy (reindex b r)) (thenRun hy (reindex w r))

end ProjectedCensusFV2ExpressionTime

#print axioms ProjectedCensusFV2ExpressionTime.ET
#print axioms ProjectedCensusFV2ExpressionTime.move
#print axioms ProjectedCensusFV2ExpressionTime.literal
#print axioms ProjectedCensusFV2ExpressionTime.variableTime
#print axioms ProjectedCensusFV2ExpressionTime.combine
#print axioms ProjectedCensusFV2ExpressionTime.affine
