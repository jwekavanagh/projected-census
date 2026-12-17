module
public import Research.Combinatorics.ProjectedCensusFV2CensusGuard

@[expose] public section
namespace ProjectedCensusFV2CensusCopies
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

theorem shiftOne {c : α → Clause} (hk : NatTime x k) (h : Poly x (fun i => clause (c i))) :
    Poly x (fun i => clause (shiftClause (k i) (c i))) := by
  obtain ⟨len,t⟩ := pieces (fun i => (c i).length) (fun i => encodeLits (c i)) h
  have u : Poly x (fun i => stream lit (c i) []) := by simpa [stream,flat] using t
  let n := fun i => (c i).length
  let f := fun i (j : ℕ) => ((c i)[j]?.getD (0,false))
  let g := fun i j => (k i + (f i j).1,(f i j).2)
  have e (i : α) : shiftClause (k i) (c i) = (List.range (n i)).map (g i) := by
    apply List.ext_getElem
    · simp [n,shiftClause]
    intro j hj _
    have lt : j < (c i).length := by simpa [shiftClause] using hj
    simp [f,g,shiftClause,List.getElem?_eq_getElem lt]
  simp only [clause,e,List.length_map,List.length_range,← flat,List.flatMap_map]
  apply concat len
  apply generate n (fun i j => lit (g i j)) len
  have lt (a : Index n) : a.val.2 < (c a.val.1).length := a.property
  have y := ProjectedCensusFV2CountedParser.access splitLit (fun a : Index n => c a.val.1)
    (fun _ => []) (fun a : Index n => a.val.2) lt (lift u) (params_spec x n).1
  let v := fun a : Index n => (c a.val.1)[a.val.2]'(lt a)
  obtain ⟨j,b⟩ := pieces (fun a => (v a).1) (fun a => [(v a).2]) y
  unfold ProjectedCensusFV2RangeLoop.Pointwise
  simp only [g,f,fun a => List.getElem?_eq_getElem (lt a),Option.getD_some]
  exact concat (plus _ _ (lift hk) j) b

theorem shifted (hk : NatTime x k) (h : FormTime x cs) :
    FormTime x (fun i => shiftCNF (k i) (cs i)) := by
  simp only [FormTime,form,shiftCNF,List.map_map,Function.comp_def]
  apply transform (β := fun _ => Clause) cs (fun _ => clause)
    (fun i c => clause (shiftClause (k i) c)) h
  let u := fun p : Σ _ : α, Clause => x p.1
  let v := fun p : Σ _ : α, Clause => clause p.2
  exact shiftOne (k := fun p : Σ _ : α, Clause => k p.1) (c := fun p => p.2)
    (thenRun (first u v) (reindex hk Sigma.fst)) (second u v)

theorem copies (hk : NatTime x k) (hb : NatTime x b) (hp : NatTime x p) (h : FormTime x cs) :
    FormTime x (fun i => copyCNF (cs i) (k i) (b i) (p i)) := by
  have e (F : CNF) (k b p : ℕ) : copyCNF F k b p =
      (List.range b).flatMap (fun j => shiftCNF (p+j*k) F) := by
    induction b generalizing p with
    | zero => rfl
    | succ b ih =>
      rw [copyCNF,ih,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
      simp only [Nat.succ_mul,Nat.zero_mul,Nat.add_zero,
        show ∀ j, p+(j*k+k) = p+k+j*k from fun j => by omega]
  simp only [e]
  apply formRange _ _ hb
  exact shifted (plus _ _ (lift (n := b) hp) (mul _ _ (params_spec x b).1 (lift hk)))
    (cs := fun q => cs q.val.1) (lift h)

end ProjectedCensusFV2CensusCopies

#print axioms ProjectedCensusFV2CensusCopies.shiftOne
#print axioms ProjectedCensusFV2CensusCopies.shifted
#print axioms ProjectedCensusFV2CensusCopies.copies
