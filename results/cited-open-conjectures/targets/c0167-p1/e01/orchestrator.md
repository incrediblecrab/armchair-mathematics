{
  "action": "swarm",
  "reason": "Two disjoint copies of K_s give equality, and joining them by one edge gives connected graphs whose gap tends to zero. This supplies a near-equality seed without assuming that two cliques are the only promising regime.",
  "hypothesis": {
    "idea": "Concentrating edges at a small interface between two dense cores might lower R more than it lowers λ₂. Test this alongside an unrestricted small-graph search.",
    "why": "The exact identity n/2 − R = (1/2)Σ_{uv∈E}(1/√d_u − 1/√d_v)² isolates the effect of degree imbalance. On 2s vertices, failure occurs exactly when this deficit exceeds s−1−λ₂.",
    "compute": "In parallel, enumerate small connected graphs, vary the interface between two cliques from a single bridge to concentrated stars and rectangles, and search unequal clique or independent-set blow-ups of small connected templates using equitable quotients. For any apparent failure, give the explicit graph and a rational t with R < t+1 by exact radical comparison and at least two eigenvalues above t by exact inertia of A−tI."
  }
}
