module
public import Research.Combinatorics.ProjectedCensusFV2QueryTime

@[expose] public section
namespace ProjectedCensusFV2TupleQueries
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

open ProjectedCensusFV8G (Verifier)
open ProjectedCensusFV2Exact (dimension dimension_bounds readBit)
open ProjectedCensusFV2Explicit (parameters)
open ProjectedCensusFV2Projection (coordinateProjection)
open ProjectedCensusFV2Masks (queries)
open ProjectedCensusFV2Search (Bits)
open ProjectedCensusFV2FieldWire (FieldTime)
open ProjectedCensusFV2ParityRows (wires)
open ProjectedCensusFV2Comparator (encodedHashQuery)

theorem listRange (n : α → ℕ) (f : α → ℕ → Word) (hn : NatTime x n)
    (h : Poly (params x n) (fun a => f a.val.1 a.val.2)) :
    Poly x (fun i => serialize ((List.range (n i)).map (f i))) := by
  apply pack
  simp only [data,List.flatMap_map]
  apply generate n (fun i j => emit (f i j)) hn
  exact concat (constant _ [true]) (thenRun h (escape _))

def tuple (s : Verifier) (d k j : ℕ) (a c : Bits (dimension d k)) :=
  let D := parameters d k
  letI := D.field
  queries s (coordinateProjection D.coords (dimension_bounds d k).1) readBit k j (a,c)

theorem build {d k j : α → ℕ} (s : α → Verifier)
    (hs : Poly x (fun i => encode (s i) (d i))) (hd : NatTime x d)
    (hk : NatTime x k) (hp : NatTime x (fun i => 2^k i)) (hj : NatTime x j)
    (a c : (i : α) → Bits (dimension (d i) (k i))) (ha : FieldTime x a) (hc : FieldTime x c) :
    Poly x (fun i => serialize (tuple (s i) (d i) (k i) (j i) (a i) (c i))) := by
  let r := fun i l => ProjectedCensusFV8C.Row.mk false (wires (d i) (k i) (a i) (c i) l (j i))
  refine listRange k (fun i l => encodedHashQuery (s i) (r i l)) hk ?_
  apply ProjectedCensusFV2QueryTime.query (fun v : Index k => s v.val.1)
    (fun v => d v.val.1) (fun v => r v.val.1 v.val.2) (lift hs) (constant _ [false])
  exact ProjectedCensusFV2ParityRows.time
    (d := fun v : Index k => d v.val.1) (k := fun v => k v.val.1)
    (lift hd) (lift hk) (lift hp) (lift hj) (params_spec x k).1 (fun v => v.property)
    (fun v => a v.val.1) (fun v => c v.val.1) (lift ha) (lift hc)

end ProjectedCensusFV2TupleQueries

#print axioms ProjectedCensusFV2TupleQueries.listRange
#print axioms ProjectedCensusFV2TupleQueries.tuple
#print axioms ProjectedCensusFV2TupleQueries.build
