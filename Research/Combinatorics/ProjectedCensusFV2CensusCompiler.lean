module
public import Research.Combinatorics.ProjectedCensusFV2CensusCopies

@[expose] public section
namespace ProjectedCensusFV2CensusCompiler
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
open ProjectedCensusFV2BooleanChain (fixed neg choose all same sameTime eqBlock)
open ProjectedCensusFV2AffineWire (nums)
open ProjectedCensusFV2EncodedLoop (transform)
open ProjectedCensusFV2LexTime (order)
variable {rs : α → List Row}
open ProjectedCensusFV2GateClauses (clause form FormTime join)
open ProjectedCensusFV2FormulaParser (lit flat splitLit)
open ProjectedCensusFV2CountedParser (stream)
open ProjectedCensusFV2CircuitClauses (formRange circuit)
open ProjectedCensusFV2ShortenTime (program fields)
open ProjectedCensusFV8G (Verifier smallQuery largeQuery)
variable {s : α → Verifier} {cs : α → CNF}
open ProjectedCensusFV2CensusCopies (copies)

theorem time (hp : NatTime x p) (hb : NatTime x b) (hs : Poly x (fun i => program (s i)))
    (he : ET x e) :
    FormTime x (fun i => censusQuery (p i) (b i) (s i).n (s i).o (s i).gs (e i)) := by
  obtain ⟨u,v,c,g⟩ := fields hs
  have t := plus _ _ u c
  have z := plus _ _ hp (mul _ _ hb t)
  apply join (copies t hb hp (circuit _ _ _ g c u v))
  apply circuit _ _ _ (he.2 id (ident _) z) _ z
  · simp only [compile_length]
    exact diff (plus _ _ z he.1) (n := fun _ => 1) (constant _ _)
  · simp only [compile_length]
    exact he.1

theorem small (hb : NatTime x b) (hs : Poly x (fun i => program (s i))) :
    FormTime x (fun i => smallQuery (s i).n (s i).o (b i) (s i).gs) := by
  obtain ⟨u,_,c,_⟩ := fields hs
  exact time (mul _ _ hb u) hb hs (ProjectedCensusFV2CensusGuard.small hb u (plus _ _ u c))

theorem large (hb : NatTime x b) (ha : NatTime x a) (hs : Poly x (fun i => program (s i)))
    (hr : Poly x (fun i => rows (rs i))) (pow : NatTime x (fun i => 2^(rs i).length)) :
    FormTime x (fun i => largeQuery (s i).n (s i).o (b i) (a i) (s i).gs (rs i)) := by
  obtain ⟨u,_,c,_⟩ := fields hs
  exact time (mul _ _ hb (ProjectedCensusFV2ProjectionGuard.count hr)) hb hs
    (ProjectedCensusFV2CensusGuard.large hb (plus _ _ u c) ha hr pow)

end ProjectedCensusFV2CensusCompiler

#print axioms ProjectedCensusFV2CensusCompiler.time
#print axioms ProjectedCensusFV2CensusCompiler.small
#print axioms ProjectedCensusFV2CensusCompiler.large
