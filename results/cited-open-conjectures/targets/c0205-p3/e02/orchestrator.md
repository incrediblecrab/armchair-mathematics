{
  "action": "deepen",
  "reason": "Search for critical cuts and choose vertex pairings afterward. This tests asymmetric digraphs without prescribing a seam, and it can reveal whether an existing near-miss becomes a counterexample under a different pairing.",
  "hypothesis": {
    "idea": "There is a bipartite adjacency matrix with a perfect matching M that contains every 1 lacking a private cut witness, but never pairs a row and column both of sum k+1. Contracting M then gives a counterexample.",
    "why": "Represent each vertex by a matched row and column; off-matching 1s are arcs from row to column. Strong k-connectivity is equivalent to every rectangle with nonempty sides X,Y and |X|+|Y|=n-k+1 containing a 1: an empty rectangle has disjoint vertex sides because M is present, and the remaining k-1 vertices separate X from Y. An arc is therefore critical exactly when it is the sole 1 in such a rectangle. These tests are independent of the choice of M, while the degree pair at a contracted vertex is its matched row and column sums minus one.",
    "compute": "First rematch the available explicit near-misses. Force every 1 with no private rectangle into M; reject if two forced entries share an endpoint. Forbid all sum-(k+1) to sum-(k+1) pairings and test for a perfect matching extending the forced entries. Then search unrestricted matrices at n=8 through 12 for k=3,4,5 under the same constraints, recording which scopes finish. For any hit, output the contracted arc list and degree pairs, verify connectivity under every deletion of fewer than k vertices, and give the complementary k-1 vertex blocker from a private rectangle for each arc."
  }
}
