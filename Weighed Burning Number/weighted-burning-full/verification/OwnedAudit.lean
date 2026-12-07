import Counterexample
import DynamicSemantics
import FormalConsequences
import Asymptotics
import GraphStructure
import Minimality
import Distances
import GenericDynamics
import Generalization
import ManuscriptDetails
import FullManuscript
import Audit
import IndependentAudit
import Lean

open Lean Elab Command
set_option maxRecDepth 100000
set_option maxHeartbeats 0

run_cmd do
  let ownedModules : Array String := #["Counterexample", "DynamicSemantics", "FormalConsequences", "Asymptotics", "GraphStructure", "Minimality", "Distances", "GenericDynamics", "Generalization", "ManuscriptDetails", "FullManuscript", "Audit", "IndependentAudit"]
  let targets : Array String := #["VertexWeightedBurning.Manuscript.full_manuscript", "VertexWeightedBurning.Manuscript.real_ceiling_conjecture_false", "VertexWeightedBurning.Manuscript.t4_real_counterexample", "VertexWeightedBurning.Manuscript.model_graph_eq", "VertexWeightedBurning.Formal.Generic.covers_iff_legal_completion", "VertexWeightedBurning.Formal.Generic.completion_iff_distance_balls", "VertexWeightedBurning.Formal.Generic.physical_conjecture_false", "VertexWeightedBurning.Formal.weightedDistance_uniform", "VertexWeightedBurning.Formal.uniform_weighted_ball", "VertexWeightedBurning.Formal.ceilSqrt_eq_real_ceiling", "VertexWeightedBurning.Structure.vertex_card", "VertexWeightedBurning.Structure.noncenter_card", "VertexWeightedBurning.Structure.edge_card_construction", "VertexWeightedBurning.Structure.isTree", "VertexWeightedBurning.Structure.maxDegree_eq_four", "VertexWeightedBurning.Structure.closed_noncenter_card", "VertexWeightedBurning.Formal.treeGraph_burning_lower_bound", "VertexWeightedBurning.Formal.t4_counterexample_data", "VertexWeightedBurning.Formal.t4_minimal_within_uniform_family", "VertexWeightedBurning.Formal.infinite_family_ceiling_violation", "VertexWeightedBurning.Formal.unbounded_ceiling_gap", "VertexWeightedBurning.Formal.exists_arbitrarily_large_gap", "VertexWeightedBurning.Formal.tendsto_lowerEnvelope_exact", "VertexWeightedBurning.Formal.normalizedBurning_liminf_lower_bound", "VertexWeightedBurning.Formal.tendsto_weight_order_ratio", "VertexWeightedBurning.Formal.maxWeight_not_isLittleO_order", "VertexWeightedBurning.Formal.no_unrestricted_order_error", "VertexWeightedBurning.Generalization.remark8", "VertexWeightedBurning.Generalization.clique_center_example", "VertexWeightedBurning.Generalization.star_center_example", "VertexWeightedBurning.Formal.ManuscriptDetails.t4_radius_two_ball_eq", "VertexWeightedBurning.Formal.ManuscriptDetails.t4_radius_two_ball_card", "VertexWeightedBurning.Formal.ManuscriptDetails.t4_all_floor_radii", "VertexWeightedBurning.Formal.ManuscriptDetails.t4_displayed_sources_eq_s4", "VertexWeightedBurning.Formal.ManuscriptDetails.t4_displayed_floor_cover", "VertexWeightedBurning.Formal.ManuscriptDetails.infinite_family_square_difference", "VertexWeightedBurning.Formal.ManuscriptDetails.gap_square_difference_pos", "VertexWeightedBurning.Formal.ManuscriptDetails.four_decimal_rounding"]
  let env ← getEnv
  let mut count : Nat := 0
  for module in env.allImportedModuleNames do
    if ownedModules.contains module.toString then
      logInfo m!"AUDITED_IMPORT|{module}"
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      let moduleName := env.allImportedModuleNames[idx.toNat]!.toString
      if ownedModules.contains moduleName then
        count := count + 1
        let axioms ← Lean.collectAxioms name
        for ax in axioms do
          unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
            throwError "Unapproved axiom {ax} in owned declaration {name}"
        let axText := String.intercalate "," (axioms.toList.map Name.toString)
        logInfo m!"OWNED_AXIOMS|{moduleName}|{name}|{axText}"
  logInfo m!"OWNED_DECLARATIONS|{count}"
  for target in targets do
    let name := target.toName
    let some info := env.find? name | throwError "Final theorem not found: {target}"
    unless info.isTheorem do
      throwError "Final target is not a theorem: {target}"
    let some idx := env.getModuleIdxFor? name | throwError "Final target has no imported provenance: {target}"
    let moduleName := env.allImportedModuleNames[idx.toNat]!.toString
    unless ownedModules.contains moduleName do
      throwError "Final target does not originate in an owned module: {target}"
    let axioms ← Lean.collectAxioms name
    let axText := String.intercalate "," (axioms.toList.map Name.toString)
    logInfo m!"TARGET_AXIOMS|{target}|{axText}"
