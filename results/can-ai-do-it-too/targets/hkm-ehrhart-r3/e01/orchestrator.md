{
  "action": "team",
  "reason": "A single counting formula supports three parallel searches: balanced bipartite graphs, highly unbalanced bipartite graphs, and graphs with three or more parts. Test interlacing even when both polynomials pass the root-line test: failure of (ii) alone is a counterexample.",
  "hypothesis": {
    "idea": "Test (i) on K_{m,m}, (ii) on K_{n,b} with fixed b and growing n, and both claims on multipartite types in order of increasing total size.",
    "why": "For a zero-sum lattice vector x, let T be its total positive mass and L_j its absolute mass in part j. The minimum edge-transport cost is max(T,max_j L_j): mass can move directly between different parts, and any unavoidable within-part transfer costs two edges. Thus x belongs to sP exactly when T≤s and every L_j≤s. Under T≤s, two parts cannot both violate the bound because their absolute masses sum to at most 2s.",
    "compute": "Justify the cost formula by bipartite flow. For N total vertices, count H(s) for s=0,…,N−1 by counting zero-sum vectors with T≤s and subtracting the disjoint single-part violations; cache each correction by (N,part size,s). Interpolate exactly. Transform each degree-d polynomial to i^(−d)H(−1/2+it) and use Sturm counts with multiplicities. Report the first failure with its explicit type and either a real-root count below d or rational intervals certifying a violation of the required alternating order."
  }
}
