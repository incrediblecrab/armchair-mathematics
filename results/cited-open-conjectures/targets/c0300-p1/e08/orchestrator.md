{
  "action": "deepen",
  "reason": "The order-24 maximizer attains 8/3, but none of the tested three-edge pentagon joins exceeds 21/8. A four-edge cut tests a different obstruction: two planar pieces may each admit a 3/8 law while imposing incompatible correlations on their four terminals.",
  "hypothesis": {
    "idea": "Delete the endpoints of an edge from the tight order-24 polyhedron, exposing four distinct terminals. Join this piece to another such four-terminal piece by a matching across the cut.",
    "why": "The four terminals lie on the boundary of the deletion face, so boundary-compatible matchings preserve planarity. A join admits a 3/8 law exactly when the two sides admit laws whose occupied terminal masks can be coupled disjointly. This tests all admissible laws, not just one coloring of each side.",
    "compute": "Recover the tight order-24 graph by its independence number 9. Take one deletion per edge orbit. Test joins between these pieces first, then pair them with edge-endpoint deletions from every triangle-free cubic planar polyhedron through order 22, trying all boundary-compatible matchings up to symmetry. Use a joint feasibility LP over side independent sets and disjoint pairs of four-bit masks. For any infeasible join, retain its edge list and extract integer weights w. With matched terminals identically labeled, compute A exactly as max_{S∩T=∅}(A_left(S)+A_right(T)), where each side maximum uses exactly the indicated terminal mask. Report a counterexample only after checking planarity, triangle-freeness, maximum degree three, and 3Σw>8A."
  }
}
