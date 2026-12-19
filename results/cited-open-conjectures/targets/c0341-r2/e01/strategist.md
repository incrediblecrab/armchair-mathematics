[
  {
    "idea": "For k=2, search cubic plane graphs with four or six heptagonal faces and all remaining faces squares or hexagons.",
    "why": "These graphs have maximum average degree 3, above Corollary 1's cutoff of 14/5. Euler's formula gives 2f₄−f₇=12, so they also contain the short even cycles needed to escape Theorem 2. The question is whether several heptagons together constrain independent sets more than a single heptagon does.",
    "compute": "Enumerate simple sphere triangulations on 12–15 vertices with degrees in {4,6,7} and four or six degree-7 vertices; take their plane duals. Each candidate has at most 26 vertices. Reject nonfacial 3- or 5-cycles by computing odd girth with parity BFS. Enumerate maximal independent sets and solve the fractional-coloring LP over the rationals.",
    "progress_signal": "A hit is a dual graph, its embedding, and nonnegative integer weights w with 2Σw>5M, where M is the largest enumerated independent-set weight. If there is no hit, report the largest exact χ_f in the completed census; failure of a (5:2)-coloring alone does not count."
  },
  {
    "idea": "For k=2, selectively lengthen edges of extremal pentagonal graphs. Target a weighted obstruction that the ordinary independence number provably cannot detect.",
    "why": "Start with C₅. Replace a degree-2 vertex by a path a-b-c-d, joining both a and d to both former neighbors. Each replacement adds three vertices, increases the independence number by exactly one, and adds two pentagonal faces. After t replacements, lengthening s edges from one to three gives 2|V|−5α=t−s. Hitting every pentagonal face requires s≥t+1, so a minimum-size repair can come within one unit of the uniform-weight threshold without crossing it.",
    "compute": "For t=2,3,4, generate the distinct seeds and enumerate inclusion-minimal edge sets meeting every 5-cycle, including nonfacial ones. Replace each selected edge by a three-edge path. This preserves cycle parity and raises odd girth to at least 7. Test sets of size t+1 first, skipping graphs of girth at least 7. Solve the weighted dual with an exact maximum-weight independent-set oracle: enumerate choices on the at most 17 original vertices, then optimize the two internal vertices of each replacement path independently.",
    "progress_signal": "Improving on the uniform ratio is informative; crossing 5/2 is decisive. Save the replacement sequence, selected edges, integer weights, and exact maximum M from the oracle. Accept only if 2Σw>5M."
  },
  {
    "idea": "For k=3, glue two individually feasible disks along an 8-cycle and look for incompatible fractional colorings of the boundary.",
    "why": "Each disk may meet the 7/3 bound but require different correlations among boundary vertices. The exact interface is small: an independent set meets C₈ in one of 47 possible subsets. Two distributions on independent sets glue precisely when their probabilities agree on all 47 boundary subsets.",
    "compute": "Generate disks from a chordless C₈ by adding up to three internally new paths of lengths 1–5 across bounded faces, with at most eight new vertices. Keep nonbipartite disks of odd girth at least 9. For each disk use a rational LP on independent-set probabilities summing to one, with each vertex included with probability at least 3/7. Prioritize pairs with contrasting attainable probabilities of selecting two antipodal vertices together. Test rotations and reflections, reject unions of odd girth below 9, then impose equality of all 47 boundary probabilities.",
    "progress_signal": "Disjoint attainable intervals for even one matched pair statistic certify incompatibility; overlapping intervals require the full interface LP. For an infeasible union, output the two path lists, boundary identification, and integer weights satisfying 3Σw>7M. Verify M by maximizing separately on each side for each boundary subset and subtracting the boundary weight counted twice."
  }
]
