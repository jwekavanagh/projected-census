module
public import Research.Combinatorics.ProjectedCensusFV2Triple

/-! Fixed finite control for gate-by-gate evaluation. Stack x holds the
internal program with unary addresses, y the wires in increasing order
and z the reversed prefix temporarily removed for a read or append. -/
@[expose] public section
namespace ProjectedCensusFV2Evaluator
open ProjectedCensusFV2WireCodec ProjectedCensusFV2Transducer ProjectedCensusFV2Triple
open ProjectedCensusFV8C ProjectedCensusFV8 ProjectedCensusFV8G

inductive Mode where
  | load | bit | gate | kind | constant
  | seek (purpose : Option (Option Bool))
  | back (a b : Option Bool)
  | first (a b : Bool)
  | second (a b x : Bool)
  | third (a b x : Bool)
  | fourth (last x : Bool)
  | append (v : Bool)
  | stop
  deriving DecidableEq

def labels : List Mode :=
  let bs := [false,true]
  let os := [none,some false,some true]
  [.bit,.gate,.kind,.constant,.stop,.seek none] ++
    os.map (fun a => .seek (some a)) ++
    os.flatMap (fun a => os.map (fun b => .back a b)) ++
    bs.map Mode.append ++
    bs.flatMap fun a => bs.flatMap fun b =>
      [.first a b,.fourth a b,.second a b false,.second a b true,
        .third a b false,.third a b true]

theorem complete (l : Mode) : l ∈ .load::labels := by
  cases l <;> simp [labels] <;>
    repeat' first | cases ‹Option (Option Bool)› | cases ‹Option Bool› | cases ‹Bool› | decide

def go (l : Mode) (x y z : Action) (out : Cell := none) : Option (Instr Mode) :=
  some (l,x,y,z,out)

def program : Code Mode
  | .load,some true,_,_ => go .bit .pop .stay .stay
  | .load,some false,_,_ => go (.back none none) .pop .stay .stay
  | .bit,some b,_,_ => go .load .pop .stay (.put b)
  | .gate,some true,_,_ => go .kind .pop .stay .stay
  | .gate,some false,_,_ => go (.seek none) .pop .stay .stay
  | .kind,some true,_,_ => go (.seek (some none)) .pop .stay .stay
  | .kind,some false,_,_ => go .constant .pop .stay .stay
  | .constant,some b,_,_ => go (.append b) .pop .stay .stay
  | .seek p,some true,some v,_ => go (.seek p) .pop .pop (.put v)
  | .seek none,some false,some v,_ => go .stop .pop .stay .stay (some v)
  | .seek (some a),some false,some v,_ => go (.back a (some v)) .pop .stay .stay
  | .back a b,_,_,some v => go (.back a b) .stay (.put v) .pop
  | .back _ none,_,_,none => go .gate .stay .stay .stay
  | .back none (some b),_,_,none => go (.seek (some (some b))) .stay .stay .stay
  | .back (some a) (some b),_,_,none => go (.first a b) .stay .stay .stay
  | .first a b,some x,_,_ => go (.second a b x) .pop .stay .stay
  | .second a b x,some y,_,_ => go (.third a b (if b then y else x)) .pop .stay .stay
  | .third a b x,some y,_,_ => go (.fourth (a && b) (if a then y else x)) .pop .stay .stay
  | .fourth l x,some y,_,_ => go (.append (if l then y else x)) .pop .stay .stay
  | .append b,_,some v,_ => go (.append b) .stay .pop (.put v)
  | .append b,_,none,_ => go (.back none none) .stay (.put b) .stay
  | _,_,_,_ => none

def machine := ProjectedCensusFV2Triple.compile program .load labels

def frame (l : Mode) (x y z : Word) : Frame Mode := ⟨l,x,y,z,[]⟩

def load : Word → Word → Word
  | [],r => false::r
  | b::bs,r => true::b::load bs r

def gateCode : Gate → Word
  | .constant b => [true,false,b]
  | .binary i j a b c d => true::true::(encodeNat i ++ encodeNat j ++ [a,b,c,d])

def tape (gs : List Gate) (o : ℕ) := gs.flatMap gateCode ++ (false::encodeNat o)

def input (s : Verifier) (w : Word) := load w (tape s.gs s.o)

end ProjectedCensusFV2Evaluator

#print axioms ProjectedCensusFV2Evaluator.labels
#print axioms ProjectedCensusFV2Evaluator.complete
#print axioms ProjectedCensusFV2Evaluator.go
#print axioms ProjectedCensusFV2Evaluator.program
#print axioms ProjectedCensusFV2Evaluator.machine
#print axioms ProjectedCensusFV2Evaluator.frame
#print axioms ProjectedCensusFV2Evaluator.load
#print axioms ProjectedCensusFV2Evaluator.gateCode
#print axioms ProjectedCensusFV2Evaluator.tape
#print axioms ProjectedCensusFV2Evaluator.input
