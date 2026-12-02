{
  "action": "deepen",
  "reason": "All four new R-only edge orbits came from kernels with bridges. Cutting one bridge reduces the order-23 search to pieces of at most 17 vertices, and a passing test also covers arbitrarily long chains of those pieces.",
  "hypothesis": {
    "idea": "For every arm A of order at most 17 and every internal edge e, subdividing e as the new root and attaching either exact cap, L or R, to the old port preserves at least one of the L/R guarantees.",
    "why": "Cut a bridge f of a simple order-22 cubic kernel. The two sides are odd-order arms of at least 5 vertices each, hence at most 17. If the distinguished edge is f, the known binary-join rule applies. Otherwise it lies in one side A, and the other side supplies at least the states of L or R. Extra states cannot invalidate a witness.",
    "compute": "Test one edge per automorphism orbit fixing A's old port, for both cap types. With a black external parent at the new root, enforce at most one same-color neighbor per vertex and seek total arm weight −1 with either root color. If both tests fail, retain the explicit capped arm and compute its full O/S weight sets. Test hub triples containing it for a sum in {−3,−1,1} using at most one S; only a triple missing all three sums merits independent full-graph verification."
  }
}
