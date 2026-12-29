import Lean
import Next
import Exposure

/- Dependency audit. Include generated declarations and auxiliary proofs.
   Walk the five local modules and inspect both types and bodies. -/
open Lean

run_cmd do
  let env ← getEnv
  let selected := #[`Earlier,`Moving,`Sharp,`Next,`Exposure]
  let mut names : NameSet := {}
  let mut indices := #[]
  for name in selected do
    let some i := env.header.moduleNames.idxOf? name | throwError "no local module {name}"
    indices := indices.push i
    for n in env.header.moduleData[i]!.constNames do
      names := names.insert n
  let mut lines := #[]
  for i in indices do
    for ci in env.header.moduleData[i]!.constants do
      for m in ci.getUsedConstantsAsSet do
        if names.contains m then
          lines := lines.push s!"{ci.name}\t{m}"
  IO.FS.writeFile "edges.tsv" (String.intercalate "\n" (lines.qsort (· < ·)).toList ++ "\n")
