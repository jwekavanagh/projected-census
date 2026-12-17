module
public import Research.Combinatorics.ProjectedCensusFV2CoverReply
public import Research.Combinatorics.ProjectedCensusFV2BooleanChain

@[expose] public section
namespace ProjectedCensusFV2GroupExpr
open ProjectedCensusFV2Triple ProjectedCensusFV2WireCodec ProjectedCensusFV2Time
open ProjectedCensusFV2Transducer
open ProjectedCensusFV2Envelope (Bound num input entry)
open ProjectedCensusFV2PolyLoop hiding bounded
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
open ProjectedCensusFV2Exact (digit bit bit_sum)
open ProjectedCensusFV2Search (Bits)
variable {b : α → ℕ} {v w z : (i : α) → Bits (b i)}
open ProjectedCensusFV2FieldWire

open ProjectedCensusFV8G (Verifier acceptB Accept acceptB_spec)
open ProjectedCensusFV2UnaryMath (mul power)
variable {m t j : α → ℕ} {u : α → Word}
open ProjectedCensusFV8 (wellFormed_append run run_append run_length readWire)
open ProjectedCensusFV8C (Expr eval bounded compile size andE orE compile_length compile_eval
  compile_valid eval_congr eval_and run_preserves size_pos bounded_mono)
open ProjectedCensusFV2ForcedBits (Batch Side Fits packet stream Forced)
open ProjectedCensusFV2Short (Group Live)
open ProjectedCensusFV2Predicate (select select_spec matchExpr)
open ProjectedCensusFV2ShortenTime (program fields)
open ProjectedCensusFV2ExpressionTime (ET combine variableTime literal)
open ProjectedCensusFV2ConvolutionTime (diff)
variable {s : α → Verifier} {e : α → Expr} {G : α → Group} {n d : α → ℕ}
open ProjectedCensusFV2Envelope (bits factor log_transfer)
open ProjectedCensusFV2SideCircuit (extend guardExpr)
open ProjectedCensusFV2SideRoom (base common room)
open ProjectedCensusFV2ForcedMachine (request Valid)
open ProjectedCensusFV2WireAPI (readReply)
open ProjectedCensusFV2Envelope (reply_roundtrip)
variable {S : (i : α) → Batch (t i)}
open ProjectedCensusFV2FoldCompiler (tree fold)
open ProjectedCensusFV2WidthScan (remn)
open ProjectedCensusFV2Short (Cover Correct omitted victim trim prefixes grow)
open ProjectedCensusFV2BooleanChain (choose)
open ProjectedCensusFV2PacketTime (commonTime)
variable {f : Word → Word}

def term (n : ℕ) (G : Group) (j : ℕ) (b : Bool) (i : ℕ) :=
  if i.testBit j == b then matchExpr n (G[i]?.getD []) else Expr.const false

def group (n : ℕ) (G : Group) (j : ℕ) (b : Bool) :=
  tree false true true true ((List.range G.length).map (term n G j b)) (.const false)

theorem terms (n : ℕ) (G : Group) (j : ℕ) (b : Bool) (xs : List ℕ) :
    let e := tree false true true true (xs.map (term n G j b)) (.const false)
    bounded n e ∧ size e ≤ xs.length*(4*n+2)+1 ∧
      ∀ w : Word, w.length = n → (eval (readWire w) e = true ↔
        ∃ i ∈ xs, i.testBit j = b ∧ w.take (G[i]?.getD []).length = G[i]?.getD []) := by
  induction xs with
  | nil => simp [tree,eval,size,bounded]
  | cons i xs ih =>
    let e := tree false true true true (xs.map (term n G j b)) (.const false)
    let y := term n G j b i
    let z := G[i]?.getD []
    have h : bounded n y ∧ size y ≤ 4*n+1 := by
      unfold y term matchExpr
      split
      · split
        · exact ⟨ProjectedCensusFV8C.guard_bounded _ _ _ (by omega),
            by rw [ProjectedCensusFV8C.guard_size]; omega⟩
        · simp [bounded,size]
      · simp [bounded,size]
    change bounded n (orE y e) ∧ size (orE y e) ≤ _ ∧ _
    refine ⟨⟨h.1,ih.1⟩,?_,?_⟩
    · have h1 := h.2
      have h2 : size e ≤ _ := ih.2.1
      rw [orE,size,List.length_cons,Nat.succ_mul]
      omega
    intro w hw
    change eval (readWire w) (orE y e) = true ↔ _
    have a : eval (readWire w) y = true ↔ i.testBit j = b ∧ w.take z.length = z := by
      subst n
      by_cases hit : i.testBit j = b <;>
        simp [y,term,hit,ProjectedCensusFV2Predicate.match_spec,z,eval]
    rw [ProjectedCensusFV8C.eval_or,Bool.or_eq_true,a]
    exact (or_congr Iff.rfl (ih.2.2 w hw)).trans (by simp [z])

theorem spec (n : ℕ) (G : Group) (j : ℕ) (b : Bool) :
    bounded n (group n G j b) ∧ size (group n G j b) ≤ G.length*(4*n+2)+1 ∧
      ∀ w : Word, w.length = n → (eval (readWire w) (group n G j b) = true ↔
        ∃ i, ∃ hi : i < G.length, i.testBit j = b ∧ w.take G[i].length = G[i]) := by
  have h := terms n G j b (List.range G.length)
  refine ⟨h.1,by simpa only [group,List.length_range] using h.2.1,fun w hw => ?_⟩
  apply (h.2.2 w hw).trans
  simp only [List.mem_range]
  apply exists_congr
  intro i
  by_cases hi : i < G.length <;> simp [hi]

end ProjectedCensusFV2GroupExpr

#print axioms ProjectedCensusFV2GroupExpr.term
#print axioms ProjectedCensusFV2GroupExpr.group
#print axioms ProjectedCensusFV2GroupExpr.terms
#print axioms ProjectedCensusFV2GroupExpr.spec
