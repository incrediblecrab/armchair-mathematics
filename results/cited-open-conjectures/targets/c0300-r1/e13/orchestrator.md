{
  "action": "deepen",
  "reason": "The evidence favors χ_f(G) ≤ 8/3, but does not prove it. Extending the cyclically 4-edge-connected census from 28 to 30 vertices tests a new class directly, without relying on port constraints that might fail even for a fractionally colorable graph.",
  "hypothesis": {
    "idea": "Test whether any 30-vertex dual of a simple 4-connected plane triangulation on 17 vertices violates the fractional bound.",
    "why": "These duals are planar, cubic, and triangle-free. A weighted obstruction can exist even when the ordinary independence bound has slack, so do not filter by α(G).",
    "compute": "Enumerate the triangulations up to isomorphism and take their duals. For each dual, first seek eight independent sets covering each vertex three times. If that fails, use the exact rational LP on maximal independent sets. Report a counterexample only with an edge list, nonnegative integer weights of total W, and an independently verified maximum independent-set weight A satisfying 8A < 3W."
  }
}
