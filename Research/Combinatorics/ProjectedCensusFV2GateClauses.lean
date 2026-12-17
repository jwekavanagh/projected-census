module
public import Research.Combinatorics.ProjectedCensusFV2GatePop

@[expose] public section
namespace ProjectedCensusFV2GateClauses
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

def clause (c : Clause) := encodeNat c.length ++ encodeLits c
def form (F : CNF) := serialize (F.map clause)
abbrev FormTime (x : α → Word) (F : α → CNF) := Poly x (fun i => form (F i))

theorem join {F G : α → CNF} (h : FormTime x F) (g : FormTime x G) :
    FormTime x (fun i => F i ++ G i) := by
  simp only [FormTime,form,List.map_append,ProjectedCensusFV2ListScan.codec,data,
    List.flatMap_append,List.append_assoc]
  simpa only [ProjectedCensusFV2ListScan.codec,data] using
    concat (strip _ h) (show Poly x (fun i => serialize ((G i).map clause)) from g)

theorem singleton (c : α → Clause) (h : Poly x (fun i => clause (c i))) :
    FormTime x (fun i => [c i]) :=
  concat (constant _ [true]) (pair h (constant _ [false]))

theorem unitClause {o : α → ℕ} {b : α → Bool} (ho : NatTime x o) (hb : BitTime x b) :
    FormTime x (fun i => [[(o i,b i)]]) := by
  apply singleton
  simp only [clause,encodeLits,List.length_cons,List.length_nil,List.append_nil]
  exact concat (constant _ _) (concat ho hb)

theorem three {j k o : α → ℕ} {b : α → Bool} (u v : Bool)
    (hj : NatTime x j) (hk : NatTime x k) (ho : NatTime x o) (hb : BitTime x b) :
    FormTime x (fun i => [[(j i,u),(k i,v),(o i,b i)]]) := by
  apply singleton
  simp only [clause,encodeLits,List.length_cons,List.length_nil,List.append_nil]
  exact concat (constant _ _) (concat (concat hj (constant _ [u]))
    (concat (concat hk (constant _ [v])) (concat ho hb)))

def body (r : Bin × ℕ) :=
  encodeNat r.1.j ++ (encodeNat r.1.k ++ (truth r.1 ++ encodeNat r.2))

theorem binary : FormTime body (fun r => gateCNF r.2 (bin r.1)) := by
  obtain ⟨j,t⟩ := pieces (fun r : Bin × ℕ => r.1.j)
    (fun r => encodeNat r.1.k ++ (truth r.1 ++ encodeNat r.2)) (ident body)
  obtain ⟨k,w⟩ := pieces (fun r : Bin × ℕ => r.1.k) (fun r => truth r.1 ++ encodeNat r.2) t
  have o : NatTime body Prod.snd := drop (fun _ => 4) _ (constant _ _) w
  have h : Poly body (fun r => truth r.1) := thenRun w (take 4 _)
  have v (n : ℕ) := read h (show NatTime body (fun _ => n) from constant _ _)
  have a : BitTime body (fun r => r.1.a) := v 0
  have b : BitTime body (fun r => r.1.b) := v 1
  have c : BitTime body (fun r => r.1.c) := v 2
  have d : BitTime body (fun r => r.1.d) := v 3
  exact join (three true true j k o a) (join (three true false j k o b)
    (join (three false true j k o c) (three false false j k o d)))

theorem fixed : FormTime (fun r : Bool × ℕ => r.1 :: encodeNat r.2)
    (fun r => gateCNF r.2 (.constant r.1)) :=
  unitClause (o := Prod.snd) (b := Prod.fst) (tail _) (take 1 _)

theorem one (g : α → Gate) (o : α → ℕ) (hg : Poly x (fun i => gateCode (g i)))
    (ho : NatTime x o) : FormTime x (fun i => gateCNF (o i) (g i)) := by
  refine thenRun (thenRun (concat hg ho) (tail _)) (casesOnTag binary fixed _ _ ?_)
  intro i
  dsimp only
  cases g i with
  | constant b => exact Or.inr ⟨(b,o i),rfl,rfl⟩
  | binary j k a b c d =>
    refine Or.inl ⟨(⟨j,k,a,b,c,d,[]⟩,o i),?_,rfl⟩
    simp [gateCode,body,truth,List.append_assoc]

end ProjectedCensusFV2GateClauses

#print axioms ProjectedCensusFV2GateClauses.clause
#print axioms ProjectedCensusFV2GateClauses.form
#print axioms ProjectedCensusFV2GateClauses.join
#print axioms ProjectedCensusFV2GateClauses.singleton
#print axioms ProjectedCensusFV2GateClauses.unitClause
#print axioms ProjectedCensusFV2GateClauses.three
#print axioms ProjectedCensusFV2GateClauses.body
#print axioms ProjectedCensusFV2GateClauses.binary
#print axioms ProjectedCensusFV2GateClauses.fixed
#print axioms ProjectedCensusFV2GateClauses.one
