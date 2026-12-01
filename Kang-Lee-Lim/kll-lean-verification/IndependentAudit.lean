import KLL.IndependentAudit

-- Inspect the source operations used by the path definition.
#print KLL.patchUpdatedValues
#print KLL.clusterExchangeValue
#print KLL.clusterPositiveMonomial
#print KLL.clusterNegativeMonomial
#print KLL.clusterMutateValues
#print KLL.integerFrozenMutation
#print KLL.Triangulation.mutableEdges

-- These are proved laws of every actual step, rather than path premises.
#check @KLL.clusterStep_actual_source_update
#check @KLL.SurfacePatchData.pivot_internal
#check @KLL.clusterStep_exists_at_every_mutable
#check @KLL.SurfacePatchData.integer_shear_mutation_at
#check @KLL.clusterPath_boundary_one
#check @KLL.clusterPath_exchange_mutable_only

#print axioms KLL.SurfacePatchData.pivot_internal
#print axioms KLL.clusterStep_exists_at_every_mutable
#print axioms KLL.SurfacePatchData.integer_shear_mutation_at
#print axioms KLL.clusterStep_actual_source_update
#print axioms KLL.source_cluster_polynomial_logConcavity
