module
public import Research.Combinatorics.ProjectedCensusFV2GateFrame

@[expose] public section
namespace ProjectedCensusFV2GateActions
open ProjectedCensusFV2Triple ProjectedCensusFV2WireCodec ProjectedCensusFV2Time
open ProjectedCensusFV2Transducer
open ProjectedCensusFV2Envelope (Bound num input entry)
open ProjectedCensusFV2PolyLoop
open ProjectedCensusFV8C (encodeNat)
open ProjectedCensusFV8F (msbValue)
open ProjectedCensusFV2Stream (scan)
open ProjectedCensusFV2PairPoly
open ProjectedCensusFV8G (word word_length word_value)
variable {α : Type} {x : α → Word}
open ProjectedCensusFV8 (Gate)
open ProjectedCensusFV2Evaluator (gateCode)
open ProjectedCensusFV2SkipBits (tail afterWord)
open ProjectedCensusFV2UnaryParts (pieces wire)

open ProjectedCensusFV2GateFrame

structure Data where
  b : ℕ
  pad : Word
  acc : Word
  rest : Word

def before (d : Data) (g : Gate) := frame d.b d.pad d.acc (gate d.b g ++ d.rest)
def after (d : Data) (g : Gate) := frame d.b d.pad (d.acc ++ gateCode g) d.rest

theorem fixed : Poly (fun i : Data × Bool => before i.1 (.constant i.2))
    (fun i => after i.1 (.constant i.2)) := by
  let src := fun i : Data × Bool => before i.1 (.constant i.2)
  obtain ⟨h,_,a,r⟩ := unpack (α := Data × Bool) (fun i => i.1.b) (fun i => i.1.pad) (fun i => i.1.acc)
    (fun i => false::i.2::i.1.rest) (ident src)
  have s := thenRun r (tail _)
  have t := thenRun s (take 1 _)
  exact pair h (pair (concat a (concat (constant _ [true,false]) t)) (thenRun s (tail _)))

structure Bin where
  d : Data
  j : ℕ
  k : ℕ
  a : Bool
  b : Bool
  c : Bool
  e : Bool
  wj : j < 2^d.b
  wk : k < 2^d.b
  lj : j ≤ d.pad.length
  lk : k ≤ d.pad.length

def binary (i : Bin) := Gate.binary i.j i.k i.a i.b i.c i.e
def tableBits (i : Bin) := [i.a,i.b,i.c,i.e]

theorem convert : Poly (fun i : Bin => before i.d (binary i))
    (fun i => after i.d (binary i)) := by
  let src := fun i : Bin => before i.d (binary i)
  let tailBits := fun i : Bin => tableBits i ++ i.d.rest
  let secondAddr := fun i : Bin => word i.d.b i.k ++ tailBits i
  let fields := fun i : Bin => word i.d.b i.j ++ secondAddr i
  have origin : Poly src (fun i => frame i.d.b i.d.pad i.d.acc (true::fields i)) := by
    simpa only [src,before,binary,gate,List.cons_append,List.append_assoc,fields,secondAddr,
      tailBits,tableBits] using ident src
  obtain ⟨h,w,a,r⟩ := unpack (α := Bin) (fun i => i.d.b) (fun i => i.d.pad)
    (fun i => i.d.acc) (fun i => true::fields i) origin
  have f : Poly src fields := thenRun r (tail _)
  have size (i : Bin) : i.d.pad.length ≤ (src i).length := large _ _ _ _
  have u := wire (fun i => i.d.b) Bin.j secondAddr w f Bin.wj (fun i => i.lj.trans (size i))
  have t := afterWord (fun i => i.d.b) Bin.j secondAddr w f
  have v := wire (fun i => i.d.b) Bin.k tailBits w t Bin.wk (fun i => i.lk.trans (size i))
  have z := afterWord (fun i => i.d.b) Bin.k tailBits w t
  have bits : Poly src tableBits := thenRun z (take 4 _)
  have rest : Poly src (fun i => i.d.rest) :=
    ProjectedCensusFV2SkipBits.drop (fun _ => 4) tailBits (constant _ (encodeNat 4)) z
  have g := concat (constant src [true,true]) (concat (concat u v) bits)
  exact pair h (pair (concat a g) rest)

end ProjectedCensusFV2GateActions

#print axioms ProjectedCensusFV2GateActions.Data
#print axioms ProjectedCensusFV2GateActions.before
#print axioms ProjectedCensusFV2GateActions.after
#print axioms ProjectedCensusFV2GateActions.fixed
#print axioms ProjectedCensusFV2GateActions.Bin
#print axioms ProjectedCensusFV2GateActions.binary
#print axioms ProjectedCensusFV2GateActions.tableBits
#print axioms ProjectedCensusFV2GateActions.convert
