module
public import Research.Combinatorics.ProjectedCensusFV2GateClauses
public import Research.Combinatorics.ProjectedCensusFV2TapePrep

@[expose] public section
namespace ProjectedCensusFV2CircuitClauses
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

open ProjectedCensusFV2GateClauses (clause form FormTime join unitClause one)
open ProjectedCensusFV8G (Verifier)

def block (l : List Gate) (n j : ℕ) := gateCNF (n+j) (l[j]?.getD (.constant false))

theorem blocks (l : List Gate) (n : ℕ) :
    gatesCNF n l = (List.range l.length).flatMap (block l n) := by
  induction l generalizing n with
  | nil => rfl
  | cons g l ih =>
    rw [gatesCNF,ih,List.length_cons,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
    have e : (fun i => block (g::l) n (i+1)) = block l (n+1) := by
      funext i
      simp [block,show n+(i+1) = n+1+i by omega]
    rw [e]
    rfl

theorem formRange (n : α → ℕ) (f : α → ℕ → CNF) (hn : NatTime x n)
    (h : FormTime (params x n) (fun a => f a.val.1 a.val.2)) :
    FormTime x (fun i => (List.range (n i)).flatMap (f i)) := by
  apply pack
  have t := generate n (fun i j => data ((f i j).map clause)) hn (strip _ h)
  simpa only [data,row,List.map_flatMap,List.flatMap_assoc] using t

theorem circuit (l : α → List Gate) (n o : α → ℕ)
    (hl : Poly x (fun i => tape (l i))) (hg : NatTime x (fun i => (l i).length))
    (hn : NatTime x n) (ho : NatTime x o) :
    FormTime x (fun i => circuitCNF (n i) (o i) (l i)) := by
  apply join _ (unitClause ho (show BitTime x (fun _ => true) from constant _ _))
  simp only [blocks]
  let m := fun i => (l i).length
  apply formRange m (fun i => block (l i) (n i)) hg
  have j := (params_spec x m).1
  have g := ProjectedCensusFV2GatePop.access (fun a : Index m => l a.val.1)
    (fun a => a.val.2) (fun a => a.property) (lift hl) j
  simp only [block,fun a : Index m => List.getElem?_eq_getElem
    (show a.val.2 < (l a.val.1).length from a.property),Option.getD_some]
  exact one _ _ g (plus _ _ (lift hn) j)

theorem verifier (s : α → Verifier) (d : α → ℕ) (h : Poly x (fun i => encode (s i) (d i))) :
    FormTime x (fun i => circuitCNF (s i).n (s i).o (s i).gs) := by
  obtain ⟨n,_,g,_⟩ := ProjectedCensusFV2CircuitHeader.header s d h
  exact circuit _ _ _ (thenRun h (ProjectedCensusFV2TapePrep.convertAll s d)) g n
    (thenRun h (ProjectedCensusFV2CircuitHeader.addresses s d).1)

theorem clauses (F : CNF) : (F.map clause).flatMap id = encodeClauses F := by
  induction F with
  | nil => rfl
  | cons c F ih => simp [clause,encodeClauses,ih,List.append_assoc]

theorem write (n : α → ℕ) (F : α → CNF) (hn : NatTime x n) (h : FormTime x F) :
    Poly x (fun i => encodeCNF (n i) (F i)) := by
  have a := ProjectedCensusFV2ListScan.length _ h
  simp only [List.length_map] at a
  have b := loop _ (fun _ => id) h (element x)
  simp only [clauses] at b
  exact concat (concat hn a) b

end ProjectedCensusFV2CircuitClauses

#print axioms ProjectedCensusFV2CircuitClauses.block
#print axioms ProjectedCensusFV2CircuitClauses.blocks
#print axioms ProjectedCensusFV2CircuitClauses.formRange
#print axioms ProjectedCensusFV2CircuitClauses.circuit
#print axioms ProjectedCensusFV2CircuitClauses.verifier
#print axioms ProjectedCensusFV2CircuitClauses.clauses
#print axioms ProjectedCensusFV2CircuitClauses.write
