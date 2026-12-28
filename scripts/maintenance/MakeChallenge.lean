/-
Generate `lean/Challenge.lean` and `lean/Solution.lean` for `lake comparator`.

Reads theorem names (one per line) from `$CHALLENGE_NAMES` and, for each one,
pretty-prints its statement with fully qualified names and explicit numeric
types/coercions, re-parses and re-elaborates the text, and keeps the first
printing whose elaboration is *syntactically identical* (`Expr.eqv`) to the
kernel statement. The challenge states each theorem as
`theorem Challenge.<name> : <printed statement> := by sorry`; the solution
proves the same statement by the library theorem. `lake comparator` then
certifies that every human-readable statement in `Challenge.lean` is exactly
what the library proves, with permitted axioms only, under every kernel.

Run from `lean/` (the Python driver `scripts/maintenance/make_challenge.py` does this):

    CHALLENGE_NAMES=names.txt CHALLENGE_OUT=. lake env lean ../scripts/maintenance/MakeChallenge.lean
-/
import MixedSignCoxeter

open Lean Elab Command Term Meta

def flatName (n : Name) : String :=
  "Challenge." ++ (n.toString.replace "." "__")

/-- Option sets tried in order, from most readable to most explicit. -/
def optionSets : List (List (Name × Bool)) :=
  let base := [(`pp.fullNames, true), (`pp.funBinderTypes, true), (`pp.proofs, true)]
  [ base,
    base ++ [(`pp.numericTypes, true)],
    base ++ [(`pp.numericTypes, true), (`pp.coercions, false)],
    base ++ [(`pp.numericTypes, true), (`pp.coercions, false), (`pp.notation, false)],
    base ++ [(`pp.explicit, true), (`pp.numericTypes, true), (`pp.coercions, false),
      (`pp.notation, false)] ]

def withPP (opts : List (Name × Bool)) (o : Options) : Options :=
  let o := opts.foldl (fun (o : Options) (kv : Name × Bool) => o.setBool kv.1 kv.2) o
  o.setBool `pp.oneline false

run_cmd do
  let namesFile := (← IO.getEnv "CHALLENGE_NAMES").getD "names.txt"
  let outDir := (← IO.getEnv "CHALLENGE_OUT").getD "."
  let names := ((← IO.FS.readFile namesFile).splitOn "\n").filter (· ≠ "") |>.map String.toName
  let mut chal : Array String := #[]
  let mut sol : Array String := #[]
  let mut failed : Array String := #[]
  let mut levels : Array String := #[]
  for n in names do
    let env ← getEnv
    let some ci := env.find? n | failed := failed.push s!"{n}: not found"; continue
    let lvls := ci.levelParams
    let univ := if lvls.isEmpty then "" else ".{" ++ ", ".intercalate (lvls.map toString) ++ "}"
    let mut found : Option String := none
    let mut level := 0
    for opts in optionSets do
      level := level + 1
      if found.isSome then break
      let txt ← liftTermElabM <| withOptions (withPP opts) do
        return toString (← ppExpr ci.type)
      -- Auxiliary declarations (`foo._proof_1`) are not a stable, readable vocabulary.
      if ["._proof_", ".match_", "._aux"].any (fun aux => (txt.splitOn aux).length > 1) then
        continue
      match Parser.runParserCategory env `term txt with
      | .error _ => continue
      | .ok stx =>
        -- failed attempts must not leave errors behind
        let msgs := (← get).messages
        let ok ← liftTermElabM <| withLevelNames lvls do
          try
            let e ← elabType stx
            synthesizeSyntheticMVarsNoPostponing
            let e ← instantiateMVars e
            return (!e.hasMVar && e.eqv ci.type)
          catch _ => return false
        modify fun s => { s with messages := msgs }
        if ok then
          found := some txt
          levels := levels.push s!"{n} {level}"
    -- Last resort for statements whose types embed proofs (e.g. `⟨0, by omega⟩`):
    -- elide proofs, re-prove them with `omega`/`norm_num`, and accept the text if it
    -- is definitionally equal to the kernel statement (proof irrelevance).
    if found.isNone then
      let txt ← liftTermElabM <| withOptions (withPP ((optionSets.head!.filter (·.1 != `pp.proofs)) ++
          [(`pp.proofs, false)])) do
        return toString (← ppExpr ci.type)
      let txt := txt.replace "⋯" "(by first | omega | norm_num)"
      if let .ok stx := Parser.runParserCategory env `term txt then
        let msgs := (← get).messages
        let ok ← liftTermElabM <| withLevelNames lvls do
          try
            let e ← elabType stx
            synthesizeSyntheticMVarsNoPostponing
            let e ← instantiateMVars e
            return (!e.hasMVar && (← isDefEq e ci.type))
          catch _ => return false
        modify fun s => { s with messages := msgs }
        if ok then
          found := some txt
          levels := levels.push s!"{n} proof-irrelevant"
    match found with
    | none => failed := failed.push s!"{n}: no printing round-trips"
    | some txt =>
      let body := txt.replace "\n" "\n    "
      chal := chal.push s!"-- {n}\ntheorem {flatName n}{univ} :\n    {body} := by\n  sorry\n"
      sol := sol.push s!"theorem {flatName n}{univ} :\n    {body} :=\n  @{n}{if lvls.isEmpty then "" else ".{" ++ ", ".intercalate (lvls.map toString) ++ "}"}\n"
  let hdr (k : String) :=
    s!"/-\n{k} for `lake comparator`. GENERATED by scripts/maintenance/make_challenge.py; do not edit.\n-/\nimport MixedSignCoxeter\n\nset_option autoImplicit false\nset_option linter.unusedVariables false\nset_option linter.unreachableTactic false\nset_option linter.unusedTactic false\nset_option linter.style.nameCheck false\n\n"
  IO.FS.writeFile (outDir ++ "/Challenge.lean") (hdr "Challenge statements" ++ "\n".intercalate chal.toList)
  IO.FS.writeFile (outDir ++ "/Solution.lean") (hdr "Solution" ++ "\n".intercalate sol.toList)
  IO.FS.writeFile (outDir ++ "/challenge_failed.txt") ("\n".intercalate failed.toList)
  IO.FS.writeFile (outDir ++ "/challenge_levels.txt") ("\n".intercalate levels.toList ++ "\n")
  logInfo m!"{chal.size} statements round-trip, {failed.size} failed"
