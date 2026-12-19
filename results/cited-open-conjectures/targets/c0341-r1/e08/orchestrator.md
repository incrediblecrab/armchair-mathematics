{
  "action": "deepen",
  "reason": "The icosahedron search fixed every face length and used only one path per edge. A complementary pair of paths constrains terminal overlap from both sides while preserving planarity. This tests the same highly connected core without fixing facial lengths or parities.",
  "hypothesis": {
    "idea": "At k=2, replace each icosahedron edge e by two internally disjoint private paths of lengths x_e and 7−x_e, with x_e in {2,4,6}. Seek a globally eligible assignment whose terminal constraints are fractionally incompatible.",
    "why": "In a target coloring, sample a palette color uniformly and let S be the terminals carrying it. Each terminal has marginal 2/5. Write d_e=5 Pr[exactly one endpoint of e lies in S]. The even path requires d_e≤x_e, and the odd path requires d_e≥x_e−2. These bounds are also sufficient: clear denominators and extend along each private path independently. Thus an LP on just 4096 terminal subsets tests fractional feasibility exactly.",
    "compute": "Search the three-valued edge assignments by SAT. Forbid each choice of paths around a simple core cycle whose lengths sum to 3 or 5; the two-path cycles already have length 7. For each surviving assignment, try an integral (5:2)-terminal coloring first, then the exact marginal LP if needed. A feasible distribution certifies the whole box d_e≤x_e≤d_e+2: block that box and its symmetry images, not just the tested assignment. If the LP is infeasible, emit the 30 edge lengths, verify odd girth on the expanded graph, and extract integer vertex weights with an exact independent-set computation proving 2w(V)>5α_w."
  }
}
