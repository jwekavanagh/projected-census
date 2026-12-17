module
public import Research.Combinatorics.ProjectedCensusFV2CountedParser

@[expose] public section
namespace ProjectedCensusFV2FormulaParser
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

def lit (a : ℕ × Bool) := encodeNat a.1 ++ [a.2]

theorem flat (c : Clause) : c.flatMap lit = encodeLits c := by
  induction c <;> simp_all [lit,encodeLits]

theorem flatClauses (F : CNF) : F.flatMap clause = encodeClauses F := by
  induction F <;> simp_all [clause,encodeClauses]

theorem splitLit : Split lit := by
  let x := fun p : (ℕ × Bool) × Word => lit p.1 ++ p.2
  have h : Poly x (fun p => encodeNat p.1.1 ++ (p.1.2 :: p.2)) := by
    simpa only [x,lit,List.append_assoc,List.singleton_append] using ident x
  obtain ⟨j,t⟩ := pieces _ _ h
  have b : Poly x (fun p => [p.1.2]) := thenRun t (take 1 _)
  exact pair (concat j b) (thenRun t (tail _))

theorem splitClause : Split clause := by
  let x := fun p : Clause × Word => clause p.1 ++ p.2
  have h : Poly x (fun p => encodeNat p.1.length ++ stream lit p.1 p.2) := by
    simpa only [x,clause,stream,flat,List.append_assoc] using ident x
  have t := thenRun h (suffix splitLit Prod.fst Prod.snd (fun p => p.1.length) (fun _ => le_rfl))
  have u : Poly x Prod.snd := by simpa [stream] using t
  have c := ProjectedCensusFV2EntryTime.backwards (ident x)
  have v := ProjectedCensusFV2SkipBits.drop _ _ (thenRun u (ProjectedCensusFV2UnaryMath.length _)) c
  have z : Poly x (fun p => clause p.1) := by
    simpa [x] using ProjectedCensusFV2EntryTime.backwards v
  exact pair z u

theorem header (h : Poly x (fun i => encodeCNF (n i) (cs i))) :
    NatTime x n ∧ NatTime x (fun i => (cs i).length) ∧
    Poly x (fun i => stream clause (cs i) []) := by
  have e (i : α) : encodeCNF (n i) (cs i) =
      encodeNat (n i) ++ (encodeNat (cs i).length ++ stream clause (cs i) []) := by
    simp [encodeCNF,stream,flatClauses]
  simp only [e] at h
  obtain ⟨a,t⟩ := pieces _ _ h
  exact ⟨a,pieces _ _ t⟩

theorem parse (h : Poly x (fun i => encodeCNF (n i) (cs i))) :
    FormTime x cs := by
  obtain ⟨_,len,t⟩ := header h
  let k := fun i => (cs i).length
  let f := fun i (j : ℕ) => clause ((cs i)[j]?.getD [])
  have e (i : α) : (cs i).map clause = (List.range (k i)).map (f i) := by
    apply List.ext_getElem
    · simp [k]
    intro j hj _
    have lt : j < (cs i).length := by simpa using hj
    simp [f,List.getElem?_eq_getElem lt]
  simp only [FormTime,form,e]
  apply listRange k f len
  have lt (a : Index k) : a.val.2 < (cs a.val.1).length := a.property
  simp only [f,fun a : Index k => List.getElem?_eq_getElem (lt a),Option.getD_some]
  exact ProjectedCensusFV2CountedParser.access splitClause (fun a : Index k => cs a.val.1)
    (fun _ => []) (fun a : Index k => a.val.2) lt (lift t) (params_spec x k).1

end ProjectedCensusFV2FormulaParser

#print axioms ProjectedCensusFV2FormulaParser.lit
#print axioms ProjectedCensusFV2FormulaParser.flat
#print axioms ProjectedCensusFV2FormulaParser.flatClauses
#print axioms ProjectedCensusFV2FormulaParser.splitLit
#print axioms ProjectedCensusFV2FormulaParser.splitClause
#print axioms ProjectedCensusFV2FormulaParser.header
#print axioms ProjectedCensusFV2FormulaParser.parse
