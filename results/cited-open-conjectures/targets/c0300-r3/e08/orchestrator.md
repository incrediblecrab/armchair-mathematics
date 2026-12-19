{
  "action": "deepen",
  "reason": "The tight order-32 census is closed. A more direct test of the fractional conjecture is to add adjacent vertices to a tight core: each endpoint may be available often enough on its own, yet the two may compete for the same samples. This can be tested exactly without enumerating independent sets of every extension.",
  "hypothesis": {
    "idea": "A tight core may lose fractional 8/3-colorability after a planar subcubic extension whose new vertices induce a matching plus isolated vertices.",
    "why": "At p=3/8, the sampled set on the tight core must be maximum. Let A_x mean that it avoids all core neighbors of a new vertex x. Each x needs P(A_x)≥p, and each new edge xy also needs P(A_x∪A_y)≥2p. These conditions are sufficient under one common core distribution: for each edge, split the samples where both endpoints are available to meet their demands, then make the choices for distinct components independently conditional on the core set.",
    "compute": "Enumerate such extensions of the connected tight cores at orders 8, 16, 24 and 32, including nonmaximal cores. Use only spare degree, check planarity and triangle-freeness on the whole extension, and omit new leaves, which always extend at p. Solve the stated inequalities over distributions on maximum core sets with every core marginal equal to p. For any infeasible case, report the full edge list and nonnegative integer weights w, and verify 8α_w<3w(V) by exact maximum-weight independent-set computation on the full graph."
  }
}
