import Audit
import Lean.Util.FoldConsts

open Lean

/- Only project modules can reference a project theorem. Follow the elaborated
   terms, including automatically generated auxiliary declarations. -/
run_cmd do
  let h := (← getEnv).header
  let localModules := h.moduleData.filter fun md =>
    md.constants.any (fun c => (`GoldbachReview).isPrefixOf c.name)
  let mut names : NameSet := {}
  for md in localModules do
    for c in md.constants do
      names := names.insert c.name
  let mut output := ""
  for md in localModules do
    for c in md.constants do
      let mut deps := #[]
      for d in c.getUsedConstantsAsSet do
        if names.contains d then deps := deps.push d.toString
      output := output ++ c.name.toString ++ "\t" ++ String.intercalate "\t" deps.toList ++ "\n"
  IO.FS.writeFile ".lake/uses.tsv" output
  logInfo m!"Project modules: {localModules.size}"
