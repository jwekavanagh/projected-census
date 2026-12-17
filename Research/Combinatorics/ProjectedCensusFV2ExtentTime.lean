module
public import Research.Combinatorics.ProjectedCensusFV2UnaryMaximum

@[expose] public section
namespace ProjectedCensusFV2ExtentTime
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
open ProjectedCensusFV2FormulaParser (lit flat splitLit)
open ProjectedCensusFV2Original (extent extent_spec)

def wires (c : Clause) := c.map (fun l => l.1+1)

theorem clauseTime (h : Poly x (fun i => clause (cl i))) :
    Poly x (fun i => codes (wires (cl i))) := by
  obtain ⟨len,t⟩ := pieces (fun i => (cl i).length) (fun i => encodeLits (cl i)) h
  have u : Poly x (fun i => stream lit (cl i) []) := by simpa [stream,flat] using t
  let k := fun i => (cl i).length
  let f := fun i (j : ℕ) => encodeNat (((cl i)[j]?.getD (0,false)).1+1)
  have e (i : α) : (wires (cl i)).map encodeNat = (List.range (k i)).map (f i) := by
    apply List.ext_getElem
    · simp [k,wires]
    intro j hj _
    have lt : j < (cl i).length := by simpa [wires] using hj
    simp [f,wires,List.getElem?_eq_getElem lt]
  simp only [codes,e]
  apply listRange k f len
  have lt (a : Index k) : a.val.2 < (cl a.val.1).length := a.property
  have g := ProjectedCensusFV2CountedParser.access splitLit (fun a : Index k => cl a.val.1)
    (fun _ => []) (fun a : Index k => a.val.2) lt (lift u) (params_spec x k).1
  let v := fun a : Index k => (cl a.val.1)[a.val.2]'(lt a)
  have j := (pieces (fun a => (v a).1) (fun a => [(v a).2]) g).1
  simp only [f,fun a => List.getElem?_eq_getElem (lt a),Option.getD_some]
  exact plus _ (fun _ => 1) j (constant _ _)

theorem time (hk : NatTime x k) (h : FormTime x cs) :
    NatTime x (fun i => extent (cs i) (k i)) := by
  apply ProjectedCensusFV2UnaryMaximum.time hk
  have u := ProjectedCensusFV2EncodedLoop.expand (β := fun _ => Clause)
    cs (fun _ => clause) (fun _ c => (wires c).map encodeNat) h
    (clauseTime (cl := fun p : Σ _ : α, Clause => p.2)
      (second (fun p : Σ _ : α, Clause => x p.1) (fun p => clause p.2)))
  simpa only [codes,List.map_flatMap,wires,Function.comp_def] using u

theorem query (hk : NatTime x k) (h : FormTime x cs) :
    Poly x (fun i => program (verifier (extent (cs i) (k i)) (cs i)
      (extent_spec (cs i) (k i)).2)) :=
  ProjectedCensusFV2FormulaCompiler.compileTime (time hk h) h _

end ProjectedCensusFV2ExtentTime

#print axioms ProjectedCensusFV2ExtentTime.wires
#print axioms ProjectedCensusFV2ExtentTime.clauseTime
#print axioms ProjectedCensusFV2ExtentTime.time
#print axioms ProjectedCensusFV2ExtentTime.query
