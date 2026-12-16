import Lean

/-! Lean 4.32 parser and environment bridge for the project harness. -/

open Lean Lean.Elab

private def obj (xs : List (String × Json)) : Json := Json.mkObj xs

private def readHeader (path : String) : IO (String × TSyntax ``Parser.Module.header ×
    Parser.ModuleParserState) := do
  let source ← IO.FS.readFile path
  let (header, state, messages) ← Parser.parseHeader (Parser.mkInputContext source path)
  if messages.hasErrors then
    throw <| IO.userError s!"Cannot parse header: {path}"
  return (source, header, state)

private def importsJson (path : String) : IO Json := do
  let (_, header, _) ← readHeader path
  return obj [("file", toJson path),
    ("imports", toJson ((HeaderSyntax.imports header).map fun i => i.module.toString))]

private partial def treeJson (stx : Syntax) : Json :=
  obj [("kind", toJson stx.getKind.toString),
    ("text", toJson (stx.getId.toString)),
    ("start", toJson (stx.getPos?.map (·.byteIdx))),
    ("end", toJson (stx.getTailPos?.map (·.byteIdx))),
    ("args", toJson (stx.getArgs.map treeJson))]

private def commandsJson (path : String) (includeRoot := true) : IO Json := do
  let (source, header, initialState) ← readHeader path
  -- The frozen task is built before range extraction. Importing its root provides parser
  -- extensions and previously defined objects for section variables/local notations.
  let imports := HeaderSyntax.imports header
  let env ← importModules (if includeRoot then imports.push { module := `Char2Theta } else imports)
    {} 0 (loadExts := true)
  let input := Parser.mkInputContext source path
  let mut state := initialState
  let mut messages : MessageLog := {}
  let mut result : Array Json := #[]
  let mut commandState := Command.mkState env {} {}
  repeat
    let scope := commandState.scopes.head!
    let (cmd, next, msgs) := Parser.parseCommand input
      { env := commandState.env, options := scope.opts,
        currNamespace := scope.currNamespace, openDecls := scope.openDecls } state messages
    if msgs.hasErrors then
      msgs.forM fun msg => msg.toString >>= IO.eprintln
      throw <| IO.userError s!"Cannot parse commands in {path}; unsupported syntax or parser error"
    result := result.push ((treeJson cmd).setObjVal! "namespace"
      (toJson (if scope.currNamespace.isAnonymous then "" else scope.currNamespace.toString)))
    if Parser.isTerminalCommand cmd then break
    if next.pos == state.pos then
      throw <| IO.userError s!"Parser made no progress in {path}"
    state := next
    messages := msgs
    let kind := cmd.getKind.toString
    if ["Lean.Parser.Command.namespace", "Lean.Parser.Command.section", "Lean.Parser.Command.end",
        "Lean.Parser.Command.open", "Lean.Parser.Command.variable", "Lean.Parser.Command.set_option",
        "Lean.Parser.Command.noncomputableSection", "Lean.Parser.Command.notation",
        "Lean.Parser.Command.mixfix"].contains kind ||
        (!includeRoot && cmd.isOfKind ``Parser.Command.declaration &&
          cmd.getArgs.any (fun a => a.isOfKind ``Parser.Command.definition ||
            a.isOfKind ``Parser.Command.abbrev)) then
      let (_, updated) ← (Frontend.elabCommandAtFrontend cmd).run { inputCtx := input }
        |>.run { commandState, parserState := state, cmdPos := cmd.getPos?.getD 0 }
      commandState := updated.commandState
      if commandState.messages.hasErrors then
        throw <| IO.userError s!"Cannot establish parser context in {path}"
  return obj [("file", toJson path), ("commands", toJson result)]

private partial def encodeExpr (e : Expr) : StateM (Std.HashMap Expr Nat × Array Json) Nat := do
  if let some id := (← get).1[e]? then return id
  let node ← match e with
    | .bvar n => pure <| toJson ("bvar", n)
    | .fvar id => pure <| toJson ("fvar", id.name.toString)
    | .mvar id => pure <| toJson ("mvar", id.name.toString)
    | .sort u => pure <| toJson ("sort", reprStr u)
    | .const n us => pure <| toJson ("const", n.toString, us.map reprStr)
    | .app f a => do pure <| toJson ("app", ← encodeExpr f, ← encodeExpr a)
    | .lam n t b bi => do pure <| toJson ("lam", n.toString, ← encodeExpr t, ← encodeExpr b, reprStr bi)
    | .forallE n t b bi => do pure <| toJson ("forall", n.toString, ← encodeExpr t, ← encodeExpr b, reprStr bi)
    | .letE n t v b nd => do pure <| toJson ("let", n.toString, ← encodeExpr t, ← encodeExpr v, ← encodeExpr b, nd)
    | .lit l => pure <| toJson ("lit", reprStr l)
    | .mdata _ b => return ← encodeExpr b
    | .proj n i b => do pure <| toJson ("proj", n.toString, i, ← encodeExpr b)
  let (cache, nodes) ← get
  let id := nodes.size
  set (cache.insert e id, nodes.push node)
  return id

private def environmentJson (root : String) (modulePrefix : String) (targets : List String) : IO Json := do
  let env ← importModules #[{ module := root.toName }] {} 0
  let mut declarations : Array Json := #[]
  for (name, info) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let moduleName := env.allImportedModuleNames[idx]!
    if modulePrefix.toName.isPrefixOf moduleName && targets.contains name.toString then
      let (typeRoot, (_, nodes)) := encodeExpr info.type |>.run ({}, #[])
      declarations := declarations.push <| obj [
        ("name", toJson name.toString), ("module", toJson moduleName.toString),
        ("type", toJson ((obj [("root", toJson typeRoot), ("nodes", toJson nodes)]).compress)),
        ("kind", toJson (match info with
          | .thmInfo _ => "theorem" | .defnInfo _ => "definition"
          | .axiomInfo _ => "axiom" | _ => "other"))]
  return obj [("modules", toJson (env.allImportedModuleNames.map (·.toString))),
    ("declarations", toJson declarations)]

/-- Recover the closed theorem type from a checked predicate with its declaration binders. -/
private def predicateType : Expr → Expr
  | .lam n t b bi => .forallE n t (predicateType b) bi
  | e => e

private def headerProgress (dir root owner : String) (targets : List String) : IO Json := do
  searchPathRef.modify (fun paths => System.FilePath.mk dir :: paths)
  let env ← importModules #[{module := `HeaderCheckpoint}] {} 0 (loadExts := true)
  let rows : MetaM (Array Json) := targets.toArray.mapM fun target => do
    let name := target.toName
    let refName := name ++ `harnessStatement
    let .defnInfo d ← getConstInfo refName | throwError "Missing frozen predicate for {name}"
    unless (env.getModuleIdxFor? refName).any (fun i => env.allImportedModuleNames[i]! == `HeaderCheckpoint) do
      throwError "Wrong module for {refName}"
    let type := predicateType d.value
    unless ← Meta.isProp type do throwError "Expected a proposition for {name}"
    let pending := !env.contains name
    let key := if pending then refName else name
    let info ← getConstInfo key
    unless pending do
      unless info.isTheorem && (env.getModuleIdxFor? name).any (fun i =>
          env.allImportedModuleNames[i]! == owner.toName) do
        throwError "Missing theorem in its declared module: {name}"
      unless Kernel.isDefEqGuarded env {} info.type type do
        throwError "The kernel rejected the frozen type of {name}"
    let (typeRoot, (_, nodes)) := encodeExpr type |>.run ({}, #[])
    let deps := ((info.value? (allowOpaque := true)).map Expr.getUsedConstants).getD #[]
    let lemmas := deps.filter fun dep =>
      (env.getModuleIdxFor? dep).any (fun i => (env.allImportedModuleNames[i]! == `HeaderCheckpoint || (`Char2Theta).isPrefixOf env.allImportedModuleNames[i]!)) &&
        (env.find? dep).any ConstantInfo.isTheorem
    return obj [("name", toJson target), ("module", toJson root), ("kind", toJson "theorem"),
      ("type", toJson ((obj [("root", toJson typeRoot), ("nodes", toJson nodes)]).compress)),
      ("pending", toJson pending), ("statement", toJson (← Meta.ppExpr type).pretty),
      ("basis", toJson (← findDocString? env key)),
      ("proof_lemmas", toJson (if pending then #[] else lemmas.map Name.toString |>.qsort)),
      ("axioms", toJson ((← collectAxioms key).map Name.toString).qsort)]
  return toJson (← rows.run'.toIO' {fileName := "", fileMap := FileMap.ofString ""} {env})

/-- Read proof evidence from the built environment, including axioms of imported helpers. -/
private def progressJson (root : String) (targets : List String) : IO Json := do
  let env ← importModules #[{module := root.toName}] {} 0 (loadExts := true)
  let rows : MetaM (Array Json) := targets.toArray.mapM fun target => do
    let name := target.toName
    let info ← getConstInfo name
    unless info.isTheorem do throwError "Expected an editable theorem: {name}"
    let some idx := env.getModuleIdxFor? name | throwError "Missing owning module: {name}"
    let deps := ((info.value? (allowOpaque := true)).map Expr.getUsedConstants).getD #[]
    let projectLemmas := deps.filter fun dep =>
      (env.getModuleIdxFor? dep).any (fun i => root.toName.isPrefixOf env.allImportedModuleNames[i]!) &&
        (env.find? dep).any ConstantInfo.isTheorem
    return obj [("name", toJson target), ("module", toJson env.allImportedModuleNames[idx]!.toString),
      ("statement", toJson (← Meta.ppExpr info.type).pretty),
      ("basis", toJson (← findDocString? env name)),
      ("proof_lemmas", toJson (projectLemmas.map Name.toString).qsort),
      ("axioms", toJson ((← collectAxioms name).map Name.toString).qsort)]
  return toJson (← rows.run'.toIO' {fileName := "", fileMap := FileMap.ofString ""} {env})

unsafe def main (args : List String) : IO UInt32 := do
  enableInitializersExecution
  initSearchPath (← findSysroot)
  try
    let value : Json ← match args with
      | "imports" :: paths => do pure <| toJson (← paths.toArray.mapM importsJson)
      | ["commands", path] => commandsJson path
      | ["header-commands", path] => commandsJson path false
      | "header-progress" :: dir :: root :: owner :: targets => headerProgress dir root owner targets
      | "progress" :: root :: targets => progressJson root targets
      | "environment" :: root :: modulePrefix :: targets => environmentJson root modulePrefix targets
      | _ => throw <| IO.userError "usage: Inspect.lean imports FILE... | commands FILE | environment ROOT PREFIX"
    IO.println s!"HARNESS_JSON:{value.compress}"
    return 0
  catch e =>
    IO.eprintln s!"harness inspector: {e}"
    return 1
