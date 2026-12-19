{
  "action": "deepen",
  "reason": "Every certified comparison favors C, but a breadth-first tree losing does not rule out other realizations of its degree sequence. A Wiener-budget search can close whole (n, Δ) pairs rather than one sequence at a time.",
  "hypothesis": {
    "idea": "Test whether a non-breadth-first tree beats C in the remaining small-gap cases. Prioritize pairs with a small observed spectral gap and few trees below the Wiener cutoff; skip the two exhausted sequences at n = 56.",
    "why": "Given a rational upper bound U on ρ(C), any winner must have 2W(T) < nU. Rooting at a centroid makes this cutoff usable before a tree is fully constructed: each edge above a subtree of size s contributes exactly s(n−s) to W.",
    "compute": "For fixed n and Δ, set F(1)=0. Compute F(s) by minimizing Σ[a(n−a)+F(a)] over partitions of s−1 into at most Δ−1 positive child sizes a. At the centroid allow up to Δ children, each of size at most floor(n/2). Enumerate unordered rooted shapes, pruning whenever committed cost plus the F lower bounds reaches nU/2. Keep trees of maximum degree exactly Δ and exclude C itself. For each survivor compute t=D1; discard if Σtᵢ² ≥ nU². Compare the rest by exact rational power bounds. Report an edge list and U(T)<L(C) for any winner; otherwise identify which parameter pairs were fully exhausted."
  }
}
