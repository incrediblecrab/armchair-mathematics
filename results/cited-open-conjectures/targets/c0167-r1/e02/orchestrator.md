{
  "action": "swarm",
  "reason": "The minimum-degree bound rules out every cross-edge pattern between intact equal cliques. Search instead for graphs where a few low-degree vertices reduce R while two dense cores still support a large second eigenvalue.",
  "hypothesis": {
    "idea": "Search graphs built from a small template by replacing each vertex with a clique or an independent set of adjustable size, and each template edge with a complete join. Use three searches: mirrored cores with deficient attachment vertices, unequal cores with shared or private connectors, and unrestricted connected templates on at most five cells.",
    "why": "A singleton cell can represent a missing-edge defect; a large independent cell can represent many low-degree vertices with identical neighbors. Varying cell sizes independently tests both regimes without losing an exact spectral calculation.",
    "compute": "For cell sizes n_i, form the neighbor-count quotient Q and let d_i be its row sums. Compute R exactly as Σ_i n_i Q_ii/(2d_i) + Σ_{i<j} n_i Q_ij/√(d_i d_j). Search sizes numerically, retaining both singleton defects and highly unequal sizes. For any apparent violation, report the template, cell types and integer sizes, then certify a rational q with R−1<q by exact radical bounds and at least two positive eigenvalues of the symmetric matrix diag(n_i)(Q−qI) by exact inertia. This proves λ₂>q without relying on rounded eigenvalues."
  }
}
