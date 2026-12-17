import Lean.Environment
import Lean.Util.FoldConsts

/- Print references in elaborated types and values without loading Mathlib into
one large environment. Use only trusted local build artifacts. -/
open Lean

def main (files : List String) : IO Unit := do
  for file in files do
    let priv := System.FilePath.mk (file ++ ".private")
    let mut paths := #[System.FilePath.mk file]
    if ← priv.pathExists then
      paths := paths.push (System.FilePath.mk (file ++ ".server")) |>.push priv
    let parts ← readModuleDataParts paths
    for (part, _) in parts do
      for c in part.constants do
        if c.isUnsafe then continue
        let deps := c.getUsedConstantsAsSet.toList
        IO.println (String.intercalate "\t" (c.name.toString :: deps.map toString))
