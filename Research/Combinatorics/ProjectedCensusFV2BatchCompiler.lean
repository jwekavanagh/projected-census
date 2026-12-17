module
public import Research.Combinatorics.ProjectedCensusFV2ExpressionList

@[expose] public section
namespace ProjectedCensusFV2BatchCompiler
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

def part (n : ℕ) (l : List Expr) (j : ℕ) :=
  ProjectedCensusFV8C.compile (n + before l j) (pick l j)

def addr (n : ℕ) (l : List Expr) (j : ℕ) := n + before l (j+1) - 1

theorem cons (l : List Expr) (e : Expr) (j : ℕ) :
    before (e::l) (j+1) = size e + before l j ∧ pick (e::l) (j+1) = pick l j := by
  simp [before,mass,pick]

theorem splitBatch (n : ℕ) (l : List Expr) :
    batch n l = (List.range l.length).flatMap (part n l) ∧
    outputWires n l = (List.range l.length).map (addr n l) := by
  induction l generalizing n with
  | nil => simp [batch,outputWires]
  | cons e l ih =>
    have a (j : ℕ) : part n (e::l) (j+1) = part (n+size e) l j := by
      simp only [part,(cons l e j).1,(cons l e j).2,Nat.add_assoc]
    have b (j : ℕ) : addr n (e::l) (j+1) = addr (n+size e) l j := by
      simp only [addr,(cons l e (j+1)).1,Nat.add_assoc]
    simp only [batch,outputWires,compile_length,(ih (n+size e)).1,(ih (n+size e)).2,
      List.length_cons,List.range_succ_eq_map,List.flatMap_cons,List.map_cons,
      List.flatMap_map,List.map_map,Function.comp_def]
    simp only [Nat.succ_eq_add_one,a,b]
    constructor <;> rfl

theorem length (n : ℕ) (l : List Expr) : (batch n l).length = mass l := by
  induction l generalizing n <;> simp_all [mass,batch,compile_length]

theorem time (hn : NatTime x n) (h : Family x l) :
    Poly x (fun i => tape (batch (n i) (l i))) := by
  have u := params_spec x (fun i => (l i).length)
  let r := fun a : Index (fun i => (l i).length) => a.val.1
  have t := h.2 r u.2 u.1 (fun a => a.property)
  have b := prefixTime (shift h r u.2) u.1 (fun a => Nat.le_of_lt a.property)
  simp only [fun i => (splitBatch (n i) (l i)).1,tape,List.flatMap_assoc]
  apply generate _ (fun i j => tape (part (n i) (l i) j)) h.1
  exact t.2 id (ident _) (plus _ _ (lift hn) b)

theorem outputs (hn : NatTime x n) (h : Family x l) :
    Poly x (fun i => codes (outputWires (n i) (l i))) := by
  have u := params_spec x (fun i => (l i).length)
  let r := fun a : Index (fun i => (l i).length) => a.val.1
  have b := prefixTime (shift h r u.2) (plus _ (fun _ => 1) u.1 (constant _ _))
    (fun a => a.property)
  simp only [fun i => (splitBatch (n i) (l i)).2,codes,List.map_map,Function.comp_def]
  apply listRange _ (fun i j => encodeNat (addr (n i) (l i) j)) h.1
  exact diff (plus _ _ (lift hn) b) (n := fun _ => 1) (constant _ _)

end ProjectedCensusFV2BatchCompiler

#print axioms ProjectedCensusFV2BatchCompiler.part
#print axioms ProjectedCensusFV2BatchCompiler.addr
#print axioms ProjectedCensusFV2BatchCompiler.cons
#print axioms ProjectedCensusFV2BatchCompiler.splitBatch
#print axioms ProjectedCensusFV2BatchCompiler.length
#print axioms ProjectedCensusFV2BatchCompiler.time
#print axioms ProjectedCensusFV2BatchCompiler.outputs
