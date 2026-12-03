{
  "action": "deepen",
  "reason": "Both rank-54 survivors disappeared once direct adjacency was enforced. At rank 55, test whether the same mechanism excludes whole profiles without enumerating graphs or corridor lengths.",
  "hypothesis": {
    "idea": "Use the direct-degree sequence to bound R from below and a maximum direct star to bound radius from above.",
    "why": "Let h be the number of reduced endpoints and g the largest direct degree. Extend a direct g-star to a spanning tree of the endpoints, realizing each other tree edge by a corridor of length at most 3. A tree path uses at most two star edges, so its diameter is at most L=3(h−1−g)+min(g,2). Every omitted vertex is within distance 2 of an endpoint, including vertices on loops and tails. Thus rad≤ceil(L/2)+2.",
    "compute": "Starting at k=55, apply the mixed screen. For each survivor, minimize W=Σ_{ij∈F}1/√(d_i d_j) over simple direct graphs F with prescribed degrees a_i, using a minimum-cost f-factor. Infeasibility rules out the profile. Otherwise R≥W+Σ_i[(c_i−a_i)/√(2d_i)+b_i/√d_i]; compare this with ceil(L/2)+1 using certified rational bounds. Also use the same W in the direct defect bound Σ_i a_i/d_i−2W. Advance ranks in batches if these tests close them; enumerate realizations only for unresolved profiles. Count a failure only with an explicit graph, exact radius, and certified R<rad−1."
  }
}
