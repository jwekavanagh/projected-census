module
public import Research.Combinatorics.ProjectedCensusFV2MixedFold

@[expose] public section
namespace ProjectedCensusFV2BooleanChain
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
open ProjectedCensusFV8E (notE lexGuard shiftCNF shiftClause copyCNF censusQuery)
open ProjectedCensusFV8F (pairsAt equalBlock belowBits cutoffGuard cutoffCode allIndex allExpr
  orderAt projectionEq shiftRow smallGuard largeGuard)
open ProjectedCensusFV2MixedFold (tree fold Flags)
open ProjectedCensusFV2GuardTime (range)
open ProjectedCensusFV2UnaryMath (mul)
open ProjectedCensusFV2BinaryInteger (halvesTime parity binary)
open ProjectedCensusFV2CoeffTime (leTime)
variable {a b p j : α → ℕ} {w : α → Word}

theorem fixed (b : Bool) : ET x (fun _ => .const b) :=
  literal (constant _ _)

theorem neg (h : ET x e) : ET x (fun i => notE (e i)) :=
  combine false true true false h (fixed true)

theorem choose {z : α → Bool} (hz : BitTime x z) (he : ET x e) (hf : ET x f) :
    ET x (fun i => if z i then e i else f i) := by
  constructor
  · simp only [NatTime,apply_ite size,apply_ite encodeNat]
    exact conditional hz he.1 hf.1
  · intro β r y k hy hk
    have u (i : β) : tape (ProjectedCensusFV8C.compile (k i)
        (if z (r i) then e (r i) else f (r i))) =
        if z (r i) then tape (ProjectedCensusFV8C.compile (k i) (e (r i)))
        else tape (ProjectedCensusFV8C.compile (k i) (f (r i))) := by cases z (r i) <;> rfl
    simp only [u]
    exact conditional (thenRun hy (reindex hz r)) (he.2 r hy hk) (hf.2 r hy hk)

theorem all (h : Family x l) : ET x (fun i => allExpr (l i)) := by
  have e (v : List Expr) : allExpr v = ProjectedCensusFV2FoldCompiler.tree
      false false false true v (.const true) := by
    induction v with
    | nil => rfl
    | cons a v ih => rw [allExpr,ih]; rfl
  simp only [e]
  exact ProjectedCensusFV2FoldCompiler.fold _ _ _ _ h (fixed true)

def same (a b j : ℕ) := notE (xorE (.input (a+j)) (.input (b+j)))

theorem sameTime (ha : NatTime x a) (hb : NatTime x b) (hj : NatTime x j) :
    ET x (fun i => same (a i) (b i) (j i)) :=
  neg (combine false true true false (variableTime (plus _ _ ha hj)) (variableTime (plus _ _ hb hj)))

theorem eqBlock (ha : NatTime x a) (hb : NatTime x b) (hp : NatTime x p) :
    ET x (fun i => equalBlock (a i) (b i) (p i)) := by
  have e (a b p : ℕ) : equalBlock a b p = allIndex p (same a b) := by
    induction p generalizing a b with
    | zero => rfl
    | succ p ih =>
      have u (j : ℕ) : same a b (j+1) = same (a+1) (b+1) j := by
        simp [same,show a+(j+1) = a+1+j by omega,show b+(j+1) = b+1+j by omega]
      rw [equalBlock,ih]
      simp only [allIndex,List.range_succ_eq_map,List.map_cons,List.map_map,
        Function.comp_def,Nat.succ_eq_add_one,u]
      rfl
  simp only [e]
  exact all (range p (fun i => same (a i) (b i)) hp
    (sameTime (lift ha) (lift hb) (params_spec x p).1))

end ProjectedCensusFV2BooleanChain

#print axioms ProjectedCensusFV2BooleanChain.fixed
#print axioms ProjectedCensusFV2BooleanChain.neg
#print axioms ProjectedCensusFV2BooleanChain.choose
#print axioms ProjectedCensusFV2BooleanChain.all
#print axioms ProjectedCensusFV2BooleanChain.same
#print axioms ProjectedCensusFV2BooleanChain.sameTime
#print axioms ProjectedCensusFV2BooleanChain.eqBlock
