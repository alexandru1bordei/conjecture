import KLL.Conjecture

-- Complete universally quantified types of the three final public targets.
#check @KLL.kang_lee_lim_conjecture
#check @KLL.kang_lee_lim_conjecture_maximalNoncrossing
#check @KLL.source_cluster_polynomial_logConcavity

-- Their dependence is limited to the standard classical Lean axioms.
#print axioms KLL.kang_lee_lim_conjecture
#print axioms KLL.kang_lee_lim_conjecture_maximalNoncrossing
#print axioms KLL.source_cluster_polynomial_logConcavity

-- Polynomial representation is defined by literal source mutation paths.
#print KLL.RepresentsClusterArc
#print KLL.ClusterPath
#print KLL.ClusterStep
#check @KLL.clusterStep_actual_source_update
#print axioms KLL.clusterStep_actual_source_update
