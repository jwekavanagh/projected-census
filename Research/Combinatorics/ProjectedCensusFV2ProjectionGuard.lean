module
public import Research.Combinatorics.ProjectedCensusFV2CutoffTime

@[expose] public section
namespace ProjectedCensusFV2ProjectionGuard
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

open ProjectedCensusFV8C (zeroRow)

theorem shifted (hk : NatTime x k) {r : α → Row}
    (hr : Poly x (fun i => ProjectedCensusFV2AffineWire.code (r i))) :
    Poly x (fun i => ProjectedCensusFV2AffineWire.code (shiftRow (k i) (r i))) := by
  obtain ⟨a,b⟩ := ProjectedCensusFV2AffineWire.fieldsTime hr
  simp only [ProjectedCensusFV2AffineWire.code,shiftRow,nums,List.map_map,Function.comp_def]
  apply concat a
  apply transform (β := fun _ => ℕ) (fun i => (r i).wires) (fun _ => encodeNat)
    (fun i j => encodeNat (k i+j)) b
  let u := fun p : Σ _ : α, ℕ => x p.1
  let v := fun p : Σ _ : α, ℕ => encodeNat p.2
  exact plus _ _ (thenRun (first u v) (reindex hk Sigma.fst)) (second u v)

def test (a k : ℕ) (rs : List Row) (j : ℕ) :=
  notE (xorE (.input (a+j)) (rowExpr (shiftRow k (rs[j]?.getD zeroRow))))

theorem spec (a k : ℕ) (rs : List Row) : projectionEq a k rs = allIndex rs.length (test a k rs) := by
  induction rs generalizing a with
  | nil => rfl
  | cons r l ih =>
    have e (j : ℕ) : test a k (r::l) (j+1) = test (a+1) k l j := by
      simp [test,show a+(j+1) = a+1+j by omega]
    rw [projectionEq,ih]
    simp only [allIndex,List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map,
      Function.comp_def,Nat.succ_eq_add_one,e]
    rfl

theorem count (hr : Poly x (fun i => rows (rs i))) :
    NatTime x (fun i => (rs i).length) := by
  simpa only [List.length_map] using ProjectedCensusFV2ListScan.length _ hr

theorem time (ha : NatTime x a) (hk : NatTime x k) (hr : Poly x (fun i => rows (rs i))) :
    ET x (fun i => projectionEq (a i) (k i) (rs i)) := by
  simp only [spec]
  apply all
  apply range _ _ (count hr)
  let p := fun i => (rs i).length
  have j := (params_spec x p).1
  have t := ProjectedCensusFV2EntryAccess.defaultTime (fun q : Index p => rs q.val.1)
    ProjectedCensusFV2AffineWire.code zeroRow (lift hr) j
  exact neg (combine false true true false (variableTime (plus _ _ (lift ha) j))
    (affine (shifted (k := fun q : Index p => k q.val.1) (lift hk) t)))

end ProjectedCensusFV2ProjectionGuard

#print axioms ProjectedCensusFV2ProjectionGuard.shifted
#print axioms ProjectedCensusFV2ProjectionGuard.test
#print axioms ProjectedCensusFV2ProjectionGuard.spec
#print axioms ProjectedCensusFV2ProjectionGuard.count
#print axioms ProjectedCensusFV2ProjectionGuard.time
