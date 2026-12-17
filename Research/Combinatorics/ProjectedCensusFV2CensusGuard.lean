module
public import Research.Combinatorics.ProjectedCensusFV2ProjectionGuard

@[expose] public section
namespace ProjectedCensusFV2CensusGuard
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

theorem small (hb : NatTime x b) (hn : NatTime x n) (hk : NatTime x k) :
    ET x (fun i => smallGuard (b i) (n i) (k i)) := by
  apply all
  apply range _ _ hb
  have j := (params_spec x b).1
  have u := lift (n := b) hn
  have v := lift (n := b) hk
  have t := lift (n := b) hb
  exact combine false false false true (order t u j)
    (eqBlock (mul _ _ j u) (plus _ _ (mul _ _ t u) (mul _ _ j v)) u)

theorem large (hb : NatTime x b) (hk : NatTime x k) (ha : NatTime x a)
    (hr : Poly x (fun i => rows (rs i))) (pow : NatTime x (fun i => 2^(rs i).length)) :
    ET x (fun i => largeGuard (b i) (k i) (a i) (rs i)) := by
  apply all
  apply range _ _ hb
  have j := (params_spec x b).1
  have u := lift (n := b) (ProjectedCensusFV2ProjectionGuard.count hr)
  have v := lift (n := b) hk
  have t := lift (n := b) hb
  have y := mul _ _ j u
  have z := plus _ _ (mul _ _ t u) (mul _ _ j v)
  exact combine false false false true (order t u j)
    (combine false false false true (ProjectedCensusFV2CutoffTime.time y u (lift ha) (lift pow))
      (ProjectedCensusFV2ProjectionGuard.time (rs := fun q : Index b => rs q.val.1) y z (lift hr)))

end ProjectedCensusFV2CensusGuard

#print axioms ProjectedCensusFV2CensusGuard.small
#print axioms ProjectedCensusFV2CensusGuard.large
