module
public import Research.Combinatorics.ProjectedCensusFV2ParityRows

@[expose] public section
namespace ProjectedCensusFV2GatePop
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

structure Bin where
  j : ℕ
  k : ℕ
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  rest : Word

def bin (r : Bin) := Gate.binary r.j r.k r.a r.b r.c r.d
def truth (r : Bin) := [r.a,r.b,r.c,r.d]
def payloadOf (r : Bin) := encodeNat r.j ++ (encodeNat r.k ++ (truth r ++ r.rest))

theorem splitBin : Poly payloadOf (fun r => entry (gateCode (bin r)) ++ r.rest) := by
  obtain ⟨j,t⟩ := pieces Bin.j (fun r => encodeNat r.k ++ (truth r ++ r.rest)) (ident payloadOf)
  obtain ⟨k,w⟩ := pieces Bin.k (fun r => truth r ++ r.rest) t
  have b : Poly payloadOf truth := thenRun w (take 4 _)
  have r : Poly payloadOf Bin.rest := drop (fun _ => 4) _ (constant _ _) w
  exact pair (concat (constant _ [true,true]) (concat (concat j k) b)) r

theorem splitConst :
    Poly (fun r : Bool × Word => r.1 :: r.2)
      (fun r => entry (gateCode (.constant r.1)) ++ r.2) :=
  pair (concat (constant _ [true,false]) (take 1 _)) (tail _)

theorem splitGate (g : α → Gate) (t : α → Word) :
    Poly (fun i => gateCode (g i) ++ t i) (fun i => entry (gateCode (g i)) ++ t i) := by
  refine thenRun (tail _) (casesOnTag splitBin splitConst _ _ ?_)
  intro i
  cases g i with
  | constant b => exact Or.inr ⟨(b,t i),rfl,rfl⟩
  | binary j k a b c d =>
    refine Or.inl ⟨⟨j,k,a,b,c,d,t i⟩,?_,rfl⟩
    simp [gateCode,payloadOf,truth,List.append_assoc]

def tape (l : List Gate) := l.flatMap gateCode

theorem suffix (l : α → List Gate) (n : α → ℕ) (le : ∀ i, n i ≤ (l i).length) :
    Poly (fun i => encodeNat (n i) ++ tape (l i)) (fun i => tape ((l i).drop (n i))) := by
  have u := bounded n (fun i j => tape ((l i).drop j)) input
    (by
      intro i j _
      change _ ≤ (encodeNat (n i) ++ tape ((l i).drop 0)).length
      rw [List.drop_zero,List.length_append]
      apply Nat.le_trans _ (Nat.le_add_left _ _)
      have e := congrArg (fun z => (tape z).length) (List.take_append_drop j (l i))
      simp only [tape,List.flatMap_append,List.length_append] at e ⊢
      omega)
    (by
      have lt (a : Index n) : a.val.2 < (l a.val.1).length := a.property.trans_le (le _)
      let g := fun a : Index n => (l a.val.1)[a.val.2]'(lt a)
      let t := fun a : Index n => tape ((l a.val.1).drop (a.val.2+1))
      have e (a : Index n) : tape ((l a.val.1).drop a.val.2) = gateCode (g a) ++ t a := by
        rw [List.drop_eq_getElem_cons (lt a)]
        rfl
      simp only [e]
      exact thenRun (splitGate g t) (second _ _))
  simpa only [List.drop_zero] using u

theorem access (l : α → List Gate) (n : α → ℕ) (lt : ∀ i, n i < (l i).length)
    (hl : Poly x (fun i => tape (l i))) (hn : NatTime x n) :
    Poly x (fun i => gateCode ((l i)[n i]'(lt i))) := by
  let g := fun i => (l i)[n i]'(lt i)
  let t := fun i => tape ((l i).drop (n i+1))
  have e (i : α) : tape ((l i).drop (n i)) = gateCode (g i) ++ t i := by
    rw [List.drop_eq_getElem_cons (lt i)]
    rfl
  have u := thenRun (concat hn hl) (suffix l n (fun i => (lt i).le))
  simp only [e] at u
  exact thenRun (thenRun u (splitGate g t)) (first _ _)

end ProjectedCensusFV2GatePop

#print axioms ProjectedCensusFV2GatePop.Bin
#print axioms ProjectedCensusFV2GatePop.bin
#print axioms ProjectedCensusFV2GatePop.truth
#print axioms ProjectedCensusFV2GatePop.payloadOf
#print axioms ProjectedCensusFV2GatePop.splitBin
#print axioms ProjectedCensusFV2GatePop.splitConst
#print axioms ProjectedCensusFV2GatePop.splitGate
#print axioms ProjectedCensusFV2GatePop.tape
#print axioms ProjectedCensusFV2GatePop.suffix
#print axioms ProjectedCensusFV2GatePop.access
