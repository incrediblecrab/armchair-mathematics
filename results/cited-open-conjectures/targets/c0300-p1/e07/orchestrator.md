{
  "action": "deepen",
  "reason": "The order-22 search tested marked deletions, not the fractional bound on the intact graphs. Test that gap directly, then move the mixed-pentagon search to order 24. Both searches can optimize over all vertex weights without assuming where an obstruction lies.",
  "hypothesis": {
    "idea": "A counterexample may be an intact triangle-free cubic planar polyhedron on 22 or 24 vertices, or an order-24 such graph with one vertex replaced by a pentagon.",
    "why": "Replacing a vertex by a pentagon preserves planarity, triangle-freeness and maximum degree three. Attaching its three former neighbors to consecutive pentagon vertices realizes the mixed cut exactly, so the resulting graph can be tested without imposing the stronger one-eighth overlap target.",
    "compute": "Enumerate the intact graphs first. For each order-24 graph and vertex x, also test the pentagon replacement with each neighbor of x in the middle attachment position, modulo automorphisms and reversal. On each candidate enumerate maximal independent sets and solve the exact rational LP maximizing Σ_v w_v subject to w_v≥0 and Σ_{v∈I}w_v≤1 for every listed set I. Count only an optimum strictly above 8/3 as a violation. If found, emit the edge list and scaled integer weights, and independently certify A by the include/exclude recurrence to verify 3Σ_v w_v−8A>0."
  }
}
