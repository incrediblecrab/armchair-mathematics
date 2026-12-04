{
  "action": "deepen",
  "reason": "Test a bound that applies to every graph, not just prescribed clique families. If it holds, it proves the conjecture; if it fails, the failing partitions identify asymmetric graphs worth testing exactly.",
  "hypothesis": {
    "idea": "For every bipartition with part sizes p,q, internal edge counts a,b, and c crossing edges, test whether R ≥ min{(1+√(1+8a))/2, (1+√(1+8b))/2, √(pq−c)}.",
    "why": "For a sign partition of a λ₂-eigenvector with λ₂>0, all three terms bound λ₂+1 from above. Each induced side has spectral radius at least λ₂, giving the first two bounds by Stanley's inequality. On the span of the positive and negative parts, the minimum adjacency Rayleigh quotient is λ₂. Choose a vector in that span orthogonal to the all-ones vector: its A+I quotient is at most the spectral norm of the cross-part nonedge matrix, hence at most √(pq−c).",
    "compute": "Search for a partition satisfying 2a>R(R−1), 2b>R(R−1), and pq−c>R² simultaneously. Start with unequal cliques and concentrate internal deletions and crossing additions on growing sets of exceptional vertices to lower R. For each survivor, seek a rational t>R−1 with at least two positive eigenvalues of A−tI, using exact inertia and radical enclosures. A failed partition bound alone is not a counterexample."
  }
}
