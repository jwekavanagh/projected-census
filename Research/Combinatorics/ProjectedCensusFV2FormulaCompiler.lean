module
public import Research.Combinatorics.ProjectedCensusFV2FormulaParser

@[expose] public section
namespace ProjectedCensusFV2FormulaCompiler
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
open ProjectedCensusFV2ExpressionTime (ET move literal variableTime combine affine)
open ProjectedCensusFV2ExpressionList (pick mass before Family shift before_next prefixTime massTime)
open ProjectedCensusFV2CountedParser (Split stream suffix)
open ProjectedCensusFV2GateClauses (clause form FormTime)
open ProjectedCensusFV2Original (verifier formula clauseExpr)
open ProjectedCensusFV2Masks (indexed)
open ProjectedCensusFV2FoldCompiler (tree fold)
open ProjectedCensusFV2ShortenTime (program)
variable {cs : α → CNF} {cl : α → Clause}
open ProjectedCensusFV2FormulaParser (lit flat splitLit header parse)

def term (a : ℕ × Bool) := xorE (.input a.1) (.const (!a.2))

theorem literalTime {a : α → ℕ × Bool} (h : Poly x (fun i => lit (a i))) :
    ET x (fun i => term (a i)) := by
  obtain ⟨j,b⟩ := pieces (fun i => (a i).1) (fun i => [(a i).2]) h
  exact combine false true true false (variableTime j)
    (literal (logic (fun u _ => !u) _ _ b b))

theorem clauseTime (h : Poly x (fun i => clause (cl i))) :
    ET x (fun i => clauseExpr (cl i)) := by
  have e (c : Clause) : clauseExpr c = tree false true true true (c.map term) (.const false) := by
    induction c with
    | nil => rfl
    | cons a l ih => cases a; rw [clauseExpr,ih]; rfl
  simp only [e]
  apply fold _ _ _ _ _ (literal (b := fun _ => false) (constant _ _))
  obtain ⟨len,t⟩ := pieces (fun i => (cl i).length) (fun i => encodeLits (cl i)) h
  have u : Poly x (fun i => stream lit (cl i) []) := by simpa [stream,flat] using t
  constructor
  · simpa only [List.length_map] using len
  intro β r y j hy hj lt
  simp only [List.length_map] at lt
  have g := ProjectedCensusFV2CountedParser.access splitLit (fun i => cl (r i))
    (fun _ => []) j lt (thenRun hy (reindex u r)) hj
  have eq (i : β) : pick ((cl (r i)).map term) (j i) =
      term ((cl (r i))[j i]'(lt i)) := by
    rw [pick,List.getElem?_eq_getElem (by simpa using lt i)]
    simp
  simp only [eq]
  exact literalTime g

theorem formulaTime (h : FormTime x cs) : ET x (fun i => formula (cs i)) := by
  have e (F : CNF) : formula F = tree false false false true (F.map clauseExpr) (.const true) := by
    induction F with
    | nil => rfl
    | cons a l ih => rw [formula,ih]; rfl
  simp only [e]
  apply fold _ _ _ _ _ (literal (b := fun _ => true) (constant _ _))
  constructor
  · simpa only [List.length_map] using ProjectedCensusFV2ListScan.length _ h
  intro β r y j hy hj lt
  simp only [List.length_map] at lt
  have g := ProjectedCensusFV2EncodedLoop.access (β := fun _ => Clause)
    (fun i => cs (r i)) (fun _ => clause) j lt (thenRun hy (reindex h r)) hj
  have eq (i : β) : pick ((cs (r i)).map clauseExpr) (j i) =
      clauseExpr ((cs (r i))[j i]'(lt i)) := by
    rw [pick,List.getElem?_eq_getElem (by simpa using lt i)]
    simp
  simp only [eq]
  exact clauseTime g

theorem compileTime (hn : NatTime x n) (h : FormTime x cs) (idx : ∀ i, indexed (n i) (cs i)) :
    Poly x (fun i => program (verifier (n i) (cs i) (idx i))) := by
  have e := formulaTime h
  have o := diff (plus _ _ hn e.1) (show NatTime x (fun _ => 1) from constant _ _)
  simp only [program,verifier,compile_length]
  exact concat hn (concat o (concat e.1 (e.2 id (ident _) hn)))

theorem initial (h : Poly x (fun i => encodeCNF (n i) (cs i))) (idx : ∀ i, indexed (n i) (cs i)) :
    Poly x (fun i => program (verifier (n i) (cs i) (idx i))) :=
  compileTime (header h).1 (parse h) idx

end ProjectedCensusFV2FormulaCompiler

#print axioms ProjectedCensusFV2FormulaCompiler.term
#print axioms ProjectedCensusFV2FormulaCompiler.literalTime
#print axioms ProjectedCensusFV2FormulaCompiler.clauseTime
#print axioms ProjectedCensusFV2FormulaCompiler.formulaTime
#print axioms ProjectedCensusFV2FormulaCompiler.compileTime
#print axioms ProjectedCensusFV2FormulaCompiler.initial
