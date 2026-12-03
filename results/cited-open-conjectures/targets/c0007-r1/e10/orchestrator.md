{
  "action": "deepen",
  "reason": "Target 18 vertices at (4,6). Exhaustive exclusion would give R_ord(K₄,AP₆) ≤ 18 < 19 = F(4,6). If an avoider exists, it gives an explicit candidate for the red neighbourhood of a degree-six vertex in the 25-vertex search.",
  "hypothesis": {
    "idea": "Test whether any 18-vertex avoider can be formed by gluing the closed red neighbourhoods of two red-adjacent low-blue-degree vertices. These neighbourhoods cover all but at most two vertices.",
    "why": "Peeling gives at most 62 blue edges, so a minimum-blue-degree vertex x has degree d ≤ 6. Verify d ≥ 5 by excluding a 13-vertex triangle-free-red AP₆ avoider. Some red neighbour y of x has blue degree e ≤ 7: otherwise the blue degree sum is at least (d+1)d + 8(17−d), which exceeds 124 for both d=5 and d=6. If p vertices are blue to both anchors, exactly 16−d−e+p are red to both. Those common red neighbours form a blue clique, since xy is red and a red edge among them completes K₄. A blue clique has size at most five, so p ≤ d+e−11 ≤ 2.",
    "compute": "First check all one-vertex extensions of the 301 ordered 12-vertex masks to certify the 13-vertex exclusion. Enumerate ordered triangle-free-red, AP₆-free neighbourhoods of sizes 10–12, distinguishing the opposite anchor in each. Glue pairs whose closed neighbourhoods agree on the ordered anchors and their common blue clique. Enumerate every order-preserving interleaving and placement of the p remaining vertices; solve only for edges not fixed by the two masks. Check any witness directly on all 3,060 four-sets and 18,564 six-sets. For exclusion, retain a checkable branch manifest and proof for every residual UNSAT instance."
  }
}
