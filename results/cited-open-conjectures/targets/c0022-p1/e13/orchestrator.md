{
  "action": "deepen",
  "reason": "No realized counterexample is known. A moment bound can narrow the binary Cayley search for every rank at once: throughout k−2d<√k, only minimum dual weights 1, 2, and 3 need examination.",
  "hypothesis": {
    "idea": "Exclude the entire range k−2d<√k for binary coset graphs, then test the equality case using an exact two-weight condition.",
    "why": "Write the graph as Q_k/C and let t be the minimum weight of C⊥. On a uniform diameter-d coset, set X_j=(−1)^x_j, e=k−2d, and v=(1,X₁,…,X_k). If t≥4, the signs are three-wise independent. Since e−ΣX_j=2(wt(x)−d)≥0, the matrix E[(e−ΣX_j)vvᵀ]=eI−A(K₁,ₖ) is positive semidefinite. Thus e≥√k. At equality its null vector forces every word in the coset to have weight d or k−d.",
    "compute": "For t≤3, use that the minimum dual words span C⊥: otherwise their characters identify two vertices in the injective θ₁ embedding. At t=2, group equal columns of a generator matrix of C to recover folded-cube factors. At t=3, minimum triples share at most one coordinate. With no weight-three word in C, every pair mask is at distance two, so shell uniformity forces every pair into exactly one triple. With a weight-three word in C, a pair on that triangle has the shell-one score, forcing each coordinate into exactly two minimum triples. Classify these cases by their incidence graphs. At e=√k, filter candidates by the two-weight condition before checking distance-regularity and comparing exact interior scores with both endpoints."
  }
}
