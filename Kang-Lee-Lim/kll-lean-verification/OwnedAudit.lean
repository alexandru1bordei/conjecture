import KLL
import KLL.BoundarySpecialization
import KLL.ClusterPaths
import KLL.ClusterSeeds
import KLL.Conjecture
import KLL.Exchange
import KLL.Flippable
import KLL.Flips
import KLL.Geometry
import KLL.IndependentAudit
import KLL.IntegerMutation
import KLL.MatrixFlip
import KLL.MaximalTriangulation
import KLL.NaturalCoeffs
import KLL.Newton
import KLL.Plucker
import KLL.Ptolemy
import KLL.RealRoots
import KLL.SurfaceEdges
import KLL.SurfaceFrozen
import KLL.SurfaceFrozenMutation
import KLL.SurfaceIntegral
import KLL.SurfaceMatrix
import KLL.SurfacePatch
import KLL.SurfacePrincipal
import KLL.Verified

open Lean Elab Command
set_option maxRecDepth 100000
set_option maxHeartbeats 0

run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  let mut modules : Array String := #[]
  for module in env.allImportedModuleNames do
    let moduleName := module.toString
    if moduleName == "KLL" || moduleName.startsWith "KLL." then
      logInfo m!"AUDITED_IMPORT|{moduleName}"
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      let moduleName := env.allImportedModuleNames[idx.toNat]!.toString
      if moduleName == "KLL" || moduleName.startsWith "KLL." then
        count := count + 1
        if !modules.contains moduleName then
          modules := modules.push moduleName
        let axioms ← Lean.collectAxioms name
        for ax in axioms do
          unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
            throwError "Unapproved axiom {ax} in owned declaration {name}"
        let axText := String.intercalate "," (axioms.toList.map Name.toString)
        logInfo m!"OWNED_AXIOMS|{moduleName}|{name}|{axText}"
  logInfo m!"OWNED_DECLARATIONS|{count}"
  for moduleName in modules do
    logInfo m!"OWNED_MODULE|{moduleName}"
