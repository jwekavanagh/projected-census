module
public import Research.Combinatorics.ProjectedCensusFV2EnumerationCall

@[expose] public section
namespace ProjectedCensusFV2MixedFold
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

def tree (op : ℕ → Bool) : List Expr → Expr → Expr
  | [],e => e
  | y::l,e => .bin false (op l.length) (op l.length) true y (tree op l e)

def closeAt (op : ℕ → Bool) (n : ℕ) (l : List Expr) (e : Expr) (j : ℕ) :=
  Gate.binary (n + before l (l.length-j) - 1) (n + mass l + size e + j - 1) false (op j) (op j) true

theorem tree_size (op : ℕ → Bool) (l : List Expr) (e : Expr) :
    size (tree op l e) = mass l + size e + l.length := by
  induction l with
  | nil => simp [tree,mass]
  | cons y l ih =>
    change size (.bin false (op l.length) (op l.length) true y (tree op l e)) = _
    rw [size,ih,List.length_cons,show mass (y::l) = size y + mass l by simp [mass]]
    omega

theorem expansion (op : ℕ → Bool) (l : List Expr) (e : Expr) (n : ℕ) :
    ProjectedCensusFV8C.compile n (tree op l e) =
      batch n l ++ ProjectedCensusFV8C.compile (n+mass l) e ++
        (List.range l.length).map (closeAt op n l e) := by
  induction l generalizing n with
  | nil => simp [tree,batch,mass]
  | cons y l ih =>
    have m : mass (y::l) = size y + mass l := by simp [mass]
    have same : (List.range l.length).map (closeAt op n (y::l) e) =
        (List.range l.length).map (closeAt op (n+size y) l e) := by
      apply List.map_congr_left
      intro j h
      have t := List.mem_range.mp h
      unfold closeAt
      rw [List.length_cons,show l.length+1-j = l.length-j+1 by omega,
        (ProjectedCensusFV2BatchCompiler.cons l y _).1,m]
      simp only [Nat.add_assoc]
    have last : closeAt op n (y::l) e l.length =
        Gate.binary (n+size y-1) (n+size y+size (tree op l e)-1) false (op l.length) (op l.length) true := by
      unfold closeAt
      rw [List.length_cons,Nat.add_sub_cancel_left,tree_size,m]
      have p : before (y::l) 1 = size y := by simp [before,mass]
      rw [p]
      simp only [Nat.add_assoc]
    change ProjectedCensusFV8C.compile n (.bin false (op l.length) (op l.length) true y (tree op l e)) = _
    rw [ProjectedCensusFV8C.compile,batch]
    simp only [compile_length]
    simp only [List.length_cons,List.range_succ,List.map_append,
      List.map_singleton,same,last,m,ih,List.append_assoc,Nat.add_assoc]

def Flags (x : α → Word) (l : α → List Expr) (op : α → ℕ → Bool) :=
  BitTime (params x (fun i => (l i).length)) (fun p => op p.val.1 p.val.2)

theorem closing {op : α → ℕ → Bool} (ho : Flags x l op) (hn : NatTime x n) (h : Family x l) (he : ET x e) :
    Poly x (fun i => tape ((List.range (l i).length).map (closeAt (op i) (n i) (l i) (e i)))) := by
  let k := fun i => (l i).length
  let r := fun p : Index k => p.val.1
  have u := params_spec x k
  have t : NatTime (params x k) (fun _ => 1) := constant _ _
  have s := shift h r u.2
  have left := prefixTime s (diff s.1 u.1) (fun _ => Nat.sub_le _ _)
  have v := diff (plus _ _ (lift (n := k) hn) left) t
  have w := diff (plus _ _ (lift (n := k) (plus _ _ (plus _ _ hn (massTime h)) he.1)) u.1) t
  simp only [tape,List.flatMap_map]
  apply generate k (fun i j => gateCode (closeAt (op i) (n i) (l i) (e i) j)) h.1
  exact concat (constant _ [true,true]) (concat (concat v w) (concat (constant _ [false]) (concat ho (concat ho (constant _ [true])))))

theorem fold {op : α → ℕ → Bool} (ho : Flags x l op) (h : Family x l) (he : ET x e) :
    ET x (fun i => tree (op i) (l i) (e i)) := by
  constructor
  · simp only [tree_size]
    exact plus _ _ (plus _ _ (massTime h) he.1) h.1
  · intro β r y k hy hk
    have t := shift h r hy
    simp only [expansion,tape,List.flatMap_append]
    refine concat (concat (ProjectedCensusFV2BatchCompiler.time hk t)
      (he.2 r hy (plus _ _ hk (massTime t)))) (closing (op := fun i => op (r i)) ?_ hk t (move he r hy))
    let s := fun p : Index (fun i => (l (r i)).length) =>
      (⟨(r p.val.1,p.val.2),p.property⟩ : Index (fun i => (l i).length))
    have u := params_spec y (fun i => (l (r i)).length)
    exact thenRun (concat u.1 (lift hy)) (reindex ho s)

end ProjectedCensusFV2MixedFold

#print axioms ProjectedCensusFV2MixedFold.tree
#print axioms ProjectedCensusFV2MixedFold.closeAt
#print axioms ProjectedCensusFV2MixedFold.tree_size
#print axioms ProjectedCensusFV2MixedFold.expansion
#print axioms ProjectedCensusFV2MixedFold.Flags
#print axioms ProjectedCensusFV2MixedFold.closing
#print axioms ProjectedCensusFV2MixedFold.fold
