module
public import Research.Combinatorics.ProjectedCensusFV2DecoderCompiler

@[expose] public section
namespace ProjectedCensusFV2Rewire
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
open ProjectedCensusFV8B (wireMap)
open ProjectedCensusFV8D (decoder decodedInputs validWire guardedCore guardedGates tableExprs)
variable {g : α → Gate} {gs : α → List Gate} {o : α → ℕ} {ins : α → List ℕ}

def Address (x : α → Word) (f : α → ℕ → ℕ) : Prop :=
  ∀ {β : Type} (r : β → α) {y : β → Word} {j : β → ℕ}, Poly y (fun i => x (r i)) →
    NatTime y j → NatTime y (fun i => f (r i) (j i))

theorem mapTime (hn : NatTime x n) (h : Poly x (fun i => codes (ins i))) :
    Address x (fun i => wireMap (ins i).length (n i) (ins i)) := by
  intro β r y j hy hj
  have u := thenRun hy (reindex h r)
  have t := ProjectedCensusFV2ParityCompile.count u
  have a := ProjectedCensusFV2EntryAccess.defaultTime (fun i => ins (r i)) encodeNat 0 u hj
  have b := plus _ _ (thenRun hy (reindex hn r)) (diff hj t)
  have e := conditional (ProjectedCensusFV2CoeffTime.leTime t hj) b a
  simp only [decide_eq_true_eq] at e
  have eq (i : β) : encodeNat (wireMap (ins (r i)).length (n (r i)) (ins (r i)) (j i)) =
      if (ins (r i)).length ≤ j i then encodeNat (n (r i) + (j i - (ins (r i)).length))
      else encodeNat ((ins (r i))[j i]?.getD 0) := by
    unfold wireMap
    split_ifs <;> first | rfl | omega
  simp only [NatTime,eq]
  exact e

def isBin : Gate → Bool
  | .constant _ => false
  | .binary .. => true

def unpack : Gate → Bin
  | .constant b => ⟨0,0,b,b,b,b,[]⟩
  | .binary i j a b c d => ⟨i,j,a,b,c,d,[]⟩

theorem rename {f : α → ℕ → ℕ} (hf : Address x f) (hg : Poly x (fun i => gateCode (g i))) :
    Poly x (fun i => gateCode ((g i).rename (f i))) := by
  have tag : BitTime x (fun i => isBin (g i)) := by
    have e (i : α) : ((gateCode (g i))[1]?).getD false = isBin (g i) := by cases g i <;> rfl
    simpa only [e] using ProjectedCensusFV2BitTab.read hg (n := fun _ => 1) (constant _ _)
  apply branch _ tag
  · let P := {i // isBin (g i) = true}
    let u := fun a : P => unpack (g a.val)
    have eq (a : P) : g a.val = bin (u a) := by
      have h := a.property
      unfold u
      cases q : g a.val <;> first | rfl | simp [q,isBin] at h
    have raw := thenRun (reindex hg (fun a : P => a.val)) (tail _)
    have data := thenRun raw (tail _)
    simp only [eq,bin,gateCode,List.tail_cons,List.append_assoc] at data
    obtain ⟨j,t⟩ := pieces (fun a => (u a).j)
      (fun a => encodeNat (u a).k ++ truth (u a)) data
    obtain ⟨k,v⟩ := pieces (fun a => (u a).k) (fun a => truth (u a)) t
    simp only [eq,bin,Gate.rename]
    exact concat (constant _ [true,true]) (concat (concat (hf Subtype.val (ident _) j)
      (hf Subtype.val (ident _) k)) v)
  · have e (a : {i // isBin (g i) = false}) :
        (g a.val).rename (f a.val) = g a.val := by
      have h := a.property
      cases q : g a.val <;> first | rfl | simp [q,isBin] at h
    simp only [e]
    exact reindex hg Subtype.val

theorem gates {f : α → ℕ → ℕ} (hf : Address x f) (hg : Poly x (fun i => tape (gs i)))
    (hl : NatTime x (fun i => (gs i).length)) :
    Poly x (fun i => tape ((gs i).map (fun g => g.rename (f i)))) := by
  let k := fun i => (gs i).length
  let h := fun i (j : ℕ) => ((gs i)[j]?.getD (Gate.constant false)).rename (f i)
  have eq (i : α) : (gs i).map (fun g => g.rename (f i)) = (List.range (k i)).map (h i) := by
    apply List.ext_getElem
    · simp [k]
    intro j u _
    have lt : j < (gs i).length := by simpa using u
    simp [h,List.getElem?_eq_getElem lt]
  simp only [eq,tape,List.flatMap_map]
  apply generate k (fun i j => gateCode (h i j)) hl
  unfold ProjectedCensusFV2RangeLoop.Pointwise
  simp only [h,fun a : Index k => List.getElem?_eq_getElem
    (show a.val.2 < (gs a.val.1).length from a.property),Option.getD_some]
  apply rename (f := fun a : Index k => f a.val.1)
  · intro β r y j hy hj
    exact hf (fun i => (r i).val.1) (thenRun hy (reindex (params_spec x k).2 r)) hj
  · exact ProjectedCensusFV2GatePop.access (fun a : Index k => gs a.val.1)
      (fun a => a.val.2) (fun a => a.property) (lift hg) (params_spec x k).1

end ProjectedCensusFV2Rewire

#print axioms ProjectedCensusFV2Rewire.Address
#print axioms ProjectedCensusFV2Rewire.mapTime
#print axioms ProjectedCensusFV2Rewire.isBin
#print axioms ProjectedCensusFV2Rewire.unpack
#print axioms ProjectedCensusFV2Rewire.rename
#print axioms ProjectedCensusFV2Rewire.gates
