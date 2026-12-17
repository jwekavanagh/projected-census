module
public import Research.Combinatorics.ProjectedCensusFV2ParityCompile

@[expose] public section
namespace ProjectedCensusFV2QueryTime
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

open ProjectedCensusFV8C (Row parityExpr rowExpr xorE compile_length size)
open ProjectedCensusFV2MaskTime (codes)
open ProjectedCensusFV2ConvolutionTime (diff)
open ProjectedCensusFV2ParityCompile (width count parityTime)
open ProjectedCensusFV2Comparator (encodedHashQuery hashQuery)
open ProjectedCensusFV2CircuitClauses (write circuit verifier)
open ProjectedCensusFV2GateClauses (join)
open ProjectedCensusFV8G (Verifier)

theorem paritySize {w : α → List ℕ} (h : Poly x (fun i => codes (w i))) :
    NatTime x (fun i => size (parityExpr (w i))) := by
  simp only [width]
  exact plus _ _ (ProjectedCensusFV2UnaryMath.mul (fun _ => 2) _ (constant _ _) (count h))
    (show NatTime x (fun _ => 1) from constant _ _)

theorem length {r : α → Row} (h : Poly x (fun i => codes (r i).wires)) :
    NatTime x (fun i => size (rowExpr (r i))) := by
  have u : NatTime x (fun _ => 1) := constant _ _
  simp only [rowExpr,xorE,size]
  exact plus _ _ (plus _ _ u (paritySize h)) u

theorem rowTime {r : α → Row} {n : α → ℕ} (hn : NatTime x n)
    (hb : BitTime x (fun i => (r i).constant)) (h : Poly x (fun i => codes (r i).wires)) :
    Poly x (fun i => tape (ProjectedCensusFV8C.compile (n i) (rowExpr (r i)))) := by
  have u : NatTime x (fun _ => 1) := constant _ _
  have left := plus _ _ hn u
  have a := diff left u
  have b := diff (plus _ _ left (paritySize h)) u
  simp only [rowExpr,xorE,ProjectedCensusFV8C.compile,List.length_singleton,
    compile_length,tape,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  exact concat (concat (concat (constant _ [true,false]) hb) (parityTime left h))
    (concat (constant _ [true,true]) (concat (concat a b) (constant _ [false,true,true,false])))

theorem query (s : α → Verifier) (d : α → ℕ) (r : α → Row)
    (hs : Poly x (fun i => encode (s i) (d i)))
    (hb : BitTime x (fun i => (r i).constant)) (h : Poly x (fun i => codes (r i).wires)) :
    Poly x (fun i => encodedHashQuery (s i) (r i)) := by
  obtain ⟨n,_,g,_⟩ := ProjectedCensusFV2CircuitHeader.header s d hs
  have m := plus _ _ n g
  have a := length (r := r) h
  have z := plus _ _ m a
  unfold encodedHashQuery hashQuery ProjectedCensusFV8E.attachGuard
  apply write _ _ z
  apply join (verifier s d hs)
  apply circuit _ _ _ (rowTime (r := r) m hb h) _ m
  · simp only [compile_length]
    exact diff z (show NatTime x (fun _ => 1) from constant _ _)
  · simp only [compile_length]
    exact a

end ProjectedCensusFV2QueryTime

#print axioms ProjectedCensusFV2QueryTime.paritySize
#print axioms ProjectedCensusFV2QueryTime.length
#print axioms ProjectedCensusFV2QueryTime.rowTime
#print axioms ProjectedCensusFV2QueryTime.query
