{
  "action": "deepen",
  "reason": "The path tests found a common feasible boundary law. A degree-three vertex tests a different condition: its three neighbors must be absent simultaneously with probability at least 3/8. Pairwise overlap intervals do not decide this.",
  "hypothesis": {
    "idea": "A facial tripod insertion into a tight cubic planar graph may produce three terminals that cannot be absent together often enough.",
    "why": "Subdivide three distinct edges of one face, calling the new vertices a,b,c. In the resulting patch H, maximize z = P(I avoids {a,b,c}) over distributions with every vertex marginal exactly 3/8. Adding a vertex x adjacent to a,b,c preserves planarity, subcubicity and triangle-freeness. The augmented graph admits the target coloring if and only if z ≥ 3/8: x can be selected only on empty-terminal outcomes, and any excess probability can be thinned.",
    "compute": "Start with the tight rings L = 8,12,16 from the log. Test every inequivalent facial edge triple, including consecutive and separated edges, then repeat one insertion on distinct outputs. Solve the boundary LP exactly; if it is infeasible or z < 3/8, extract nonnegative integer weights on the augmented graph and independently verify 8α_w < 3w(V) by exact maximum-weight independent set computation. Retain the edge list, weights and exact maximum; z = 3/8 is not a failure."
  }
}
