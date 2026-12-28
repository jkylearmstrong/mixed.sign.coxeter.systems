/-
Export the declaration-level dependency graph of `MixedSignCoxeter` as JSON.

Run from `lean/` after `lake build`:

    DECLGRAPH_OUT=/tmp/lean_decl_graph.json lake env lean ../scripts/analysis/DeclGraph.lean

(`python scripts/analysis/dependency_graph.py` does this for you.)

For every user-facing declaration defined in a `MixedSignCoxeter.*` module it
records the kind, module, source range, docstring presence, the axioms it
depends on (transitively, via `Lean.collectAxioms`), the other project
declarations it uses directly, and the Mathlib declarations it uses directly.
Compiler- and elaborator-generated auxiliaries (`foo._proof_1`, `foo.match_1`,
`foo.eq_1`, recursors, constructors, ...) are not nodes: edges are routed
through them to the user-facing declarations they belong to, so the graph is
what a reader of the `.lean` files would draw.

This reads the compiled `.olean` environment, so it sees exactly what the
kernel accepted, rather than parsing source text.
-/
import MixedSignCoxeter

open Lean

namespace DeclGraph

def projectRoot : Name := `MixedSignCoxeter

/-- Name components that mark elaborator-generated equation/injectivity lemmas. -/
def autoSuffixes : List String :=
  ["eq_def", "injEq", "inj", "sizeOf_spec", "noConfusionType", "noConfusion",
   "recOn", "casesOn", "below", "brecOn", "binductionOn", "ibelow", "ctorIdx",
   "toCtorIdx", "ofNat_toCtorIdx", "ctorElim", "ctorElimType"]

def isEqnName (n : Name) : Bool :=
  match n with
  | .str _ s => ["eq_", "congr_eq_"].any fun p =>
      s.startsWith p && (s.drop p.length).all Char.isDigit && s.length > p.length
  | _ => false

def isAuto (env : Environment) (n : Name) : Bool :=
  n.isInternalDetail || isEqnName n ||
  (match n with | .str _ s => autoSuffixes.contains s | _ => false) ||
  (match env.find? n with
   | some (.ctorInfo _) | some (.recInfo _) | some (.quotInfo _) => true
   | _ => false) ||
  isAuxRecursor env n || isNoConfusion env n

def moduleOf (env : Environment) (n : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? n
  env.header.moduleNames[idx.toNat]?

def inProject (env : Environment) (n : Name) : Bool :=
  match moduleOf env n with
  | some m => projectRoot.isPrefixOf m
  | none => false

def kindOf : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "def"
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .quotInfo _ => "quot"

/-- Direct dependencies of `n`, looking through auto-generated auxiliaries.
Returns (project declarations, Mathlib/core declarations). -/
partial def directDeps (env : Environment) (n : Name) : NameSet × NameSet := Id.run do
  let mut proj : NameSet := {}
  let mut ext : NameSet := {}
  let mut seen : NameSet := NameSet.empty.insert n
  let mut todo : Array Name := #[n]
  while h : todo.size > 0 do
    let cur := todo.back
    todo := todo.pop
    let some ci := env.find? cur | continue
    for d in ci.getUsedConstantsAsSet.toList do
      if seen.contains d then continue
      seen := seen.insert d
      if inProject env d then
        -- look through auxiliaries; map constructors/recursors to their type
        if isAuto env d then
          match env.find? d with
          | some (.ctorInfo c) => if c.induct != n then proj := proj.insert c.induct
          | some (.recInfo r) =>
              match r.all with
              | t :: _ => if t != n then proj := proj.insert t
              | [] => pure ()
          | _ => todo := todo.push d
        else
          proj := proj.insert d
      else
        if !isAuto env d then ext := ext.insert d
        else
          match env.find? d with
          | some (.ctorInfo c) => ext := ext.insert c.induct
          | some (.recInfo r) =>
              match r.all with
              | t :: _ => ext := ext.insert t
              | [] => pure ()
          | _ => ext := ext.insert d
  return (proj, ext)

def nameArr (s : NameSet) : Array Json :=
  (s.toList.map (·.toString)).toArray.qsort (· < ·) |>.map Json.str

end DeclGraph

open DeclGraph Elab Command in
-- Write the graph to `$DECLGRAPH_OUT` (default `lean_decl_graph.json`).
run_cmd liftCoreM do
  let env ← getEnv
  let mut out : Array Json := #[]
  let decls := env.constants.map₁.toArray.filter fun (n, _) =>
    inProject env n && !isAuto env n
  for (n, ci) in decls.qsort (fun a b => a.1.toString < b.1.toString) do
    let (proj, ext) := directDeps env n
    let axioms ← collectAxioms n
    let ranges ← findDeclarationRanges? n
    let doc ← findDocString? env n
    let line : Json := match ranges with
      | some r => Json.num r.range.pos.line
      | none => Json.null
    let endLine : Json := match ranges with
      | some r => Json.num r.range.endPos.line
      | none => Json.null
    out := out.push <| Json.mkObj [
      ("name", n.toString),
      ("kind", kindOf ci),
      ("module", ((moduleOf env n).getD .anonymous).toString),
      ("line", line),
      ("end_line", endLine),
      ("has_doc", doc.isSome),
      ("axioms", Json.arr ((axioms.map (·.toString)).qsort (· < ·) |>.map Json.str)),
      ("uses", Json.arr (nameArr proj)),
      ("uses_external", Json.arr (nameArr ext))]
  let path := (← IO.getEnv "DECLGRAPH_OUT").getD "lean_decl_graph.json"
  IO.FS.writeFile path (Json.mkObj [
    ("root", projectRoot.toString),
    ("lean_version", Lean.versionString),
    ("declarations", Json.arr out)]).compress
