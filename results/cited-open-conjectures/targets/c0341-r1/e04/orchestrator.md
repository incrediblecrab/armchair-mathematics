{
  "action": "deepen",
  "reason": "Test a four-corner seam for all k at once. The square prism with diagonals on opposite caps separates the two constraints of H_k onto distinct squares. Its eight terminals are few enough to test fractional coloring exactly, without mistaking failure of a (2k+1:k)-coloring for a counterexample.",
  "hypothesis": {
    "idea": "Use squares A0…A3 and B0…B3, spokes AiBi, and cap diagonals A0A2 and B1B3. Search subdivisions of this planar core for incompatible cap constraints, allowing asymmetric path lengths.",
    "why": "Fix each path length's parity and write q=2k+1. Give each terminal subset S a nonnegative mass x_S, with total mass q and membership mass k at each terminal. An even path of length L requires endpoint disagreement mass at most L; an odd path requires agreement mass at most L. These conditions are sufficient as well as necessary: after clearing denominators, two steps can replace up to one scaled unit of colors, and private path interiors extend independently.",
    "compute": "For each parity pattern up to symmetry, form the polyhedron k≥2, L_e≥1 (odd) or 2 (even), and sum_{e in C} L_e≥2k+3 for every core cycle C of odd parity. Test its vertices and recession rays against the 256-subset coloring LP, using the homogeneous LP for rays. Feasibility throughout excludes every k for that pattern. At a failure, extract a separating inequality and solve for integer k and parity-correct lengths strictly violating it; a fractional parameter point alone does not count. For any integer hit, expand the graph, verify odd girth, and certify nonnegative integer weights with k·w(V)>(2k+1)·α_w by exact maximum-weight independent set."
  }
}
