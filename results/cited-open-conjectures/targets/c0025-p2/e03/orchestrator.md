{
  "action": "swarm",
  "reason": "The Thompson involution calculation is still unresolved and needs only one table. In parallel, a class-table scan can test many maximal stabilizers exactly without constructing their permutation actions.",
  "hypothesis": {
    "idea": "Test Th on its involutions, and scan untested sporadic, exceptional Lie-type, and small classical simple groups in separate batches.",
    "why": "In Th, an element fixes an involution exactly when its centralizer has even order, since all involutions are conjugate. For other coset actions, a verified subgroup fusion or a known coset permutation character identifies every derangement class.",
    "compute": "For Th, sum 1/c over all odd centralizer orders c in the ordinary table, retaining repeated entries. For each G/H, take D to be the classes omitted by the subgroup fusion, or the zero classes of the coset permutation character. Compute N = Σ_{i∈D}|G|/c_i and test 325N < 89|G|. For any hit, report G, H, the omitted class labels and centralizer orders, N, and |G|. Treat missing fusion data as untested, not as an exclusion."
  }
}
