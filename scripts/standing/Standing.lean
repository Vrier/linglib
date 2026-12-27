import Lean

/-!
# What follows from an assumption

`scripts/standing.py` records which definitions and assumptions of the library are standard and
which are contested. What an assumption brings is not recorded but read here from the theorems
that state it.

    lake exe standing Mod₁ Mod₂ … -- name₁ name₂ …

imports the modules and prints as JSON, for each name, whether it resolves and whether it is a
theorem, and for each theorem of the project whose statement mentions one of the names, its
module, its docstring, its signature, and where in the statement the names stand:

* `given`: the names that head a hypothesis, instance arguments included, so that the theorem
  assumes them. A hypothesis that says something else about a name, such as its negation, does
  not count, and is listed under `other`.
* `other`: the remaining hypotheses that are propositions, as Lean prints them.
* `gives`: the name that heads the conclusion, if one does.
* `iff`: the names in a conclusion that is an equivalence.
* `mentions`: every name in the statement.

Projections, constructors and declarations that Lean generated are left out, and so are private
ones.
-/

open Lean Meta

/-- The libraries whose theorems are read. -/
def projectRoots : List Name := [`Linglib, `Studies, `Comparisons]

def moduleOf? (env : Environment) (n : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? n
  env.header.moduleNames[idx.toNat]?

/-- The constant that heads a proposition under its universal quantifiers. A proposition that is
itself conditional, `P → Q`, has none. -/
def head? (e : Expr) : MetaM (Option Name) :=
  forallTelescope e fun xs body ↦ do
    if ← xs.anyM fun x ↦ do isProp (← inferType x) then return none
    return body.getAppFn.constName?

def mentioned (items : NameSet) (e : Expr) : Array Name :=
  (e.getUsedConstants.filter items.contains).qsort Name.lt

/-- Whether a declaration is a theorem that someone wrote, rather than a part of a structure or a
declaration that Lean generated. A proposition's instance counts. -/
def isWritten (env : Environment) (c : ConstantInfo) : MetaM Bool := do
  if isPrivateName c.name || c.name.isInternalDetail || env.isProjectionFn c.name then
    return false
  unless c matches .thmInfo _ | .defnInfo _ do return false
  unless (← findDeclarationRanges? c.name).isSome do return false
  isProp c.type

def ppSignature (n : Name) : MetaM String :=
  withTheReader Core.Context (fun ctx ↦ { ctx with currNamespace := n.getPrefix }) do
    return (← PrettyPrinter.ppSignature n).fmt.pretty 90

/-- The signature of a declaration, without its universe levels. -/
def signature (c : ConstantInfo) : MetaM String := do
  let levels := ".{" ++ ", ".intercalate (c.levelParams.map toString) ++ "}"
  return (← ppSignature c.name).replace levels ""

def describe (items : NameSet) (m : Name) (c : ConstantInfo) : MetaM Json :=
  forallTelescope c.type fun xs concl ↦ do
    let mut given := #[]
    let mut other := #[]
    for x in xs do
      let ty ← inferType x
      unless ← isProp ty do continue
      match (← head? ty).filter items.contains with
      | some n => unless given.contains n do given := given.push n
      | none => other := other.push s!"{← ppExpr ty}"
    let names (ns : Array Name) : Json := toJson (ns.map Name.toString)
    return Json.mkObj [
      ("name", c.name.toString), ("module", m.toString),
      ("signature", ← signature c),
      ("doc", (← findDocString? (← getEnv) c.name).getD ""), ("given", names given), ("other", toJson other),
      ("gives", match concl.getAppFn.constName?.filter items.contains with
        | some n => Json.str n.toString | none => Json.null),
      ("iff", names (if concl.isAppOf ``Iff then mentioned items concl else #[])),
      ("mentions", names (mentioned items c.type))]

def run (names : List Name) : MetaM Json := do
  let env ← getEnv
  let items : NameSet := names.foldl .insert {}
  let roots ← names.mapM fun n ↦ do
    let isTheorem ← match env.find? n with
      | some c => isProp c.type
      | none => pure false
    return (n.toString, Json.mkObj [("found", env.contains n), ("theorem", isTheorem)])
  let mut theorems := #[]
  for m in env.header.moduleNames, data in env.header.moduleData do
    unless projectRoots.contains m.getRoot do continue
    for n in data.constNames do
      let some c := env.find? n | continue
      if (mentioned items c.type).isEmpty then continue
      if ← isWritten env c then theorems := theorems.push (← describe items m c)
  return Json.mkObj [("roots", Json.mkObj roots), ("theorems", Json.arr theorems)]

unsafe def main (args : List String) : IO UInt32 := do
  -- Notation is kept in environment extensions, which an import loads only on request.
  enableInitializersExecution
  let (mods, names) := args.span (· != "--")
  initSearchPath (← findSysroot)
  let env ← importModules (mods.map fun m ↦ { module := m.toName }).toArray {}
    (trustLevel := 1024) (loadExts := true)
  let ctx : Core.Context := { fileName := "<standing>", fileMap := default, maxHeartbeats := 0 }
  let (json, _) ← ((run (names.drop 1 |>.map String.toName)).run' {} {}).toIO ctx { env }
  IO.println json.compress
  return 0
