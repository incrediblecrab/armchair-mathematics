{
  "action": "deepen",
  "reason": "A replacement lemma could eliminate whole families at once. In particular, if the 48-vertex base is colorable, every partial or unequal diamond expansion of it is colorable too; the failed gap assignment need not be tested on each expansion.",
  "hypothesis": {
    "idea": "Replacing an edge uv by a copy of H−xy, joined by ux and yv, preserves (1²,2⁴)-colorability whenever H is simple, cubic, and 3-edge-colorable. Taking H=K₄ gives diamond insertion.",
    "why": "Choose a perfect matching M from a 3-edge-coloring of H, alternate the two ordinary colors on H−M, and four-color the conflict graph H/M by Brooks unless it is K₅. If uv is induced-colored, choose M containing xy: both joins can copy the color of uv, and every internal edge incident to x or y is ordinary. If uv is ordinary, choose M avoiding xy and give xy the ordinary color of uv. The matching edges at x and y have distinct induced colors because xy joins their endpoints. Permute those colors so each avoids the at most two exterior induced colors at its own join; each has at least two choices, so distinct choices exist.",
    "compute": "Verify the splice directly at line distances one and two. For the K₅ exception, enumerate the ten-vertex splits with a distinguished edge and test the boundary conditions for both old-edge types, not merely whole-graph colorability. Then solve the unrestricted coloring instance on the explicit 48-vertex base. A checked color word there plus the K₄ splice settles all its diamond expansions. If the base is UNSAT, emit its edge list and a checked refutation of the unrestricted coloring CNF; failure of a splice condition alone is not a counterexample."
  }
}
