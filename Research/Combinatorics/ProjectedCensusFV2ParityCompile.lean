module
public import Research.Combinatorics.ProjectedCensusFV2CircuitClauses

@[expose] public section
namespace ProjectedCensusFV2ParityCompile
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

def copyGate (i : ℕ) := Gate.binary i i false false true true
def closing (n m i : ℕ) := Gate.binary (n+m-1-i) (n+m+i) false true true false

theorem width (w : List ℕ) : size (parityExpr w) = 2*w.length+1 := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [parityExpr,xorE,size,size,ih,List.length_cons]; omega

theorem expansion (n : ℕ) (w : List ℕ) :
    ProjectedCensusFV8C.compile n (parityExpr w) = w.map copyGate ++ [.constant false] ++
      (List.range w.length).map (closing n w.length) := by
  induction w generalizing n with
  | nil => rfl
  | cons i w ih =>
    have e : closing n (w.length+1) = closing (n+1) w.length := by
      unfold closing
      rw [show n+(w.length+1) = n+1+w.length by omega]
    have f : n+1+(2*w.length+1)-1 = n+(w.length+1)+w.length := by omega
    have g : n+(w.length+1)-1-w.length = n := by omega
    rw [parityExpr,xorE,ProjectedCensusFV8C.compile,ProjectedCensusFV8C.compile]
    dsimp only
    rw [List.length_singleton,compile_length,width,ih,
      List.length_cons,List.range_succ,List.map_append,List.map_singleton]
    rw [show closing n (w.length+1) w.length =
      Gate.binary n (n+(w.length+1)+w.length) false true true false by unfold closing; rw [g]]
    simp only [e,f,List.map_cons,List.append_assoc,List.cons_append,List.nil_append,
      copyGate,Nat.add_sub_cancel]

theorem count {w : α → List ℕ} (h : Poly x (fun i => codes (w i))) :
    NatTime x (fun i => (w i).length) := by
  simpa only [List.length_map] using ProjectedCensusFV2ListScan.length _ h

theorem copies {w : α → List ℕ} (h : Poly x (fun i => codes (w i))) :
    Poly x (fun i => tape ((w i).map copyGate)) := by
  have t := loop (fun i => (w i).map encodeNat)
    (fun _ v => [true,true] ++ ((v ++ v) ++ [false,false,true,true])) h
    (concat (constant _ _) (concat (concat (element x) (element x)) (constant _ _)))
  simpa only [tape,List.flatMap_map,copyGate,gateCode,List.cons_append,List.nil_append] using t

theorem closeTime {n m : α → ℕ} (hn : NatTime x n) (hm : NatTime x m) :
    Poly x (fun i => tape ((List.range (m i)).map (closing (n i) (m i)))) := by
  have p := lift (n := m) (plus _ _ hn hm)
  have j := (params_spec x m).1
  have a := diff (diff p (show NatTime (params x m) (fun _ => 1) from constant _ _)) j
  have b := plus _ _ p j
  simp only [tape,List.flatMap_map]
  apply generate m (fun i j => gateCode (closing (n i) (m i) j)) hm
  exact concat (constant _ [true,true]) (concat (concat a b) (constant _ [false,true,true,false]))

theorem parityTime {n : α → ℕ} {w : α → List ℕ} (hn : NatTime x n)
    (h : Poly x (fun i => codes (w i))) :
    Poly x (fun i => tape (ProjectedCensusFV8C.compile (n i) (parityExpr (w i)))) := by
  simp only [expansion,tape,List.flatMap_append]
  exact concat (concat (copies h) (constant _ _)) (closeTime hn (count h))

end ProjectedCensusFV2ParityCompile

#print axioms ProjectedCensusFV2ParityCompile.copyGate
#print axioms ProjectedCensusFV2ParityCompile.closing
#print axioms ProjectedCensusFV2ParityCompile.width
#print axioms ProjectedCensusFV2ParityCompile.expansion
#print axioms ProjectedCensusFV2ParityCompile.count
#print axioms ProjectedCensusFV2ParityCompile.copies
#print axioms ProjectedCensusFV2ParityCompile.closeTime
#print axioms ProjectedCensusFV2ParityCompile.parityTime
