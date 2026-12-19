{
  "action": "extremes",
  "reason": "Search trees with many leaves but few internal vertices. With r internal vertices, coloring all leaves 0 and the internal bipartition 1 and 2 gives weight at most r+floor(r/2), regardless of the number of leaves. This keeps the minimum weight in a narrow range while allowing an exhaustive search well beyond order 20.",
  "hypothesis": {
    "idea": "Two nonisomorphic trees with at most five internal vertices may have the same stable specialization. Compare different internal cores as well as different leaf placements on the same core.",
    "why": "Deleting all leaves recovers the internal core uniquely. For each fixed core, the number of leaf allocations grows only polynomially with tree order, and two allocations are isomorphic exactly when a core isomorphism matches their leaf counts.",
    "compute": "For each order n=20 through 60, enumerate every core C on r=1 through 5 vertices and attach n-r leaves in all allocations modulo Aut(C). Require at least one leaf at each degree-one core vertex. Evaluate the rooted recurrence from the log, multiplying the factor at core vertex v by (1/(1-q)-z) raised to its attached leaf count. Pool fingerprints by n only, so cross-core collisions are retained. Split modular ties at a second valid evaluation; for every survivor, output both edge lists, their distinct canonical tree codes, and the exact polynomial difference D_n(S_T-S_T'). Only a zero polynomial certifies a counterexample."
  }
}
