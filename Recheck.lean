import Lean.Replay

/-! Desde la raíz del proyecto, ejecutar `lake env lean --run Recheck.lean`.
Lean lee los objetos en orden de importación. Se reconstruye la biblioteca
módulo a módulo sobre las dependencias externas. -/

open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let (_, inputs) ← (importModulesCore #[{module := `PlanarWL}]).run
  let mut external : ImportState := {}
  let mut project := #[]
  for name in inputs.moduleNames, data in inputs.moduleData, region in inputs.regions do
    if `PlanarWL |>.isPrefixOf name then
      project := project.push (name, data)
    else
      if data.imports.any (fun dep => !dep.runtimeOnly && (`PlanarWL).isPrefixOf dep.module) then
        throw <| IO.userError s!"La dependencia externa {name} importa el proyecto"
      external := {
        moduleNameSet := external.moduleNameSet.insert name
        moduleNames := external.moduleNames.push name
        moduleData := external.moduleData.push data
        regions := external.regions.push region }
  let imports := external.moduleNames.map fun name => {module := name : Import}
  let base ← finalizeImport external imports {} 0 (leakEnv := false) (loadExts := false)
  let mut checked := base.toKernelEnv
  let mut theorems : Std.HashMap Name TheoremVal := {}
  let mut total := 0
  let mut copies := 0
  let mut completed := 0
  let output ← IO.getStdout
  output.putStrLn s!"El núcleo vuelve a comprobar {project.size} módulos."
  output.flush
  for (name, data) in project do
    let mut logical : Std.HashMap Name ConstantInfo := {}
    for ci in data.constants do
      unless ci.isUnsafe || ci.isPartial do
        if let .axiomInfo _ := ci then throw <| IO.userError s!"Axioma del proyecto: {ci.name}"
        -- Lean puede generar el mismo lema ecuacional en distintos módulos.
        if let .thmInfo thm := ci then
          if let some previous := theorems[ci.name]? then
            unless previous == thm && (checked.find? ci.name).isSome do
              throw <| IO.userError s!"Copias distintas de {ci.name} en {name}"
            copies := copies + 1
            continue
          theorems := theorems.insert ci.name thm
        logical := logical.insert ci.name ci
    -- Los nombres privados pertenecen a cada módulo. Se conservan todos los
    -- términos ya aceptados en el entorno del núcleo.
    let env := (Environment.ofKernelEnv checked).setMainModule name
    checked := (← Environment.replay logical env).toKernelEnv
    for (n, _) in logical.toList do
      unless (checked.find? n).isSome do throw <| IO.userError s!"Falta {n} al comprobar {name}"
    total := total + logical.size
    completed := completed + 1
    if completed % 50 == 0 then
      output.putStrLn s!"{completed} módulos comprobados"
      output.flush
  for endpoint in #[`PlanarWL.Article.planarDimensionTwo, `PlanarWL.Article.iso_of_stableHistogram_of_planar] do
    unless (base.find? endpoint).isNone && (checked.find? endpoint).isSome do
      throw <| IO.userError s!"Falta la reconstrucción de {endpoint}"
  output.putStrLn s!"Aceptadas {total} declaraciones lógicas, incluidos los dos teoremas públicos. Copias idénticas de lemas ecuacionales: {copies}."
