module
public import Research.Combinatorics.ProjectedCensusFV2FoldCompiler

@[expose] public section
namespace ProjectedCensusFV2GuardTime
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
open ProjectedCensusFV2FoldCompiler (tree fold)
open ProjectedCensusFV2EntryTime (table item)
open ProjectedCensusFV8C (Entry guard validExpr outputExpr getRow zeroRow)
open ProjectedCensusFV2EncodedLoop (access)
variable {w : α → Word} {t : α → List Entry}

theorem range (n : α → ℕ) (f : α → ℕ → Expr) (hn : NatTime x n)
    (h : ET (params x n) (fun p => f p.val.1 p.val.2)) :
    Family x (fun i => (List.range (n i)).map (f i)) := by
  constructor
  · simpa only [List.length_map,List.length_range] using hn
  intro β r y j hy hj lt
  simp only [List.length_map,List.length_range] at lt
  let u := fun i => (⟨(r i,j i),lt i⟩ : Index n)
  have e (i : β) : pick ((List.range (n (r i))).map (f (r i))) (j i) = f (r i) (j i) := by
    rw [pick,List.getElem?_eq_getElem (by simpa using lt i)]
    simp
  simp only [e]
  exact move h u (concat hj hy)

def test (k : ℕ) (w : Word) (j : ℕ) :=
  xorE (.input (k+j)) (.const (!ProjectedCensusFV8.readWire w j))

theorem guard_eq (k : ℕ) (w : Word) :
    ProjectedCensusFV8C.guard k w =
      tree false false false true ((List.range w.length).map (test k w)) (.const true) := by
  induction w generalizing k with
  | nil => rfl
  | cons b w ih =>
    have e (j : ℕ) : test k (b::w) (j+1) = test (k+1) w j := by
      simp [test,ProjectedCensusFV8.readWire,show k+(j+1) = k+1+j by omega]
    rw [ProjectedCensusFV8C.guard,ih]
    simp only [List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map,
      Function.comp_def,Nat.succ_eq_add_one,e]
    rfl

theorem time (hk : NatTime x k) (hw : Poly x w) :
    ET x (fun i => ProjectedCensusFV8C.guard (k i) (w i)) := by
  have n := thenRun hw (ProjectedCensusFV2UnaryMath.length _)
  have j := (params_spec x (fun i => (w i).length)).1
  have b := ProjectedCensusFV2BitTab.read (lift hw) j
  simp only [guard_eq]
  apply fold _ _ _ _ _ (literal (b := fun _ => true) (constant _ _))
  apply range _ _ n
  exact combine false true true false (variableTime (plus _ _ (lift hk) j))
    (literal (logic (fun a _ => !a) _ _ b b))

end ProjectedCensusFV2GuardTime

#print axioms ProjectedCensusFV2GuardTime.range
#print axioms ProjectedCensusFV2GuardTime.test
#print axioms ProjectedCensusFV2GuardTime.guard_eq
#print axioms ProjectedCensusFV2GuardTime.time
