{
  "action": "deepen",
  "reason": "Every remaining anchor profile forces two disjoint blue K₅s and leaves at most seven vertices outside four blue cliques. This gives an exhaustive ordered search that also covers the T-free 90-edge case.",
  "hypothesis": {
    "idea": "Pin the four blue cliques determined by a minimum-sum red K₄ and search only for blue-edge-minimal avoiders at 89 and 90 edges.",
    "why": "For each anchor i, let Cᵢ contain i and the vertices whose only blue anchor neighbour is i. A red edge inside Cᵢ would complete a red K₅ with the other three anchors, so Cᵢ is a blue clique of size at most five. Each vertex outside the four cliques costs at least one extra anchor incidence beyond the mandatory 21. Since s≤28, at most seven lie outside, and at least two cliques have size five. In a blue-edge-minimal avoider, recolouring any blue edge between distinct Cᵢ red must create a red K₅. Its witness must use an outside vertex, since a red clique takes at most one vertex per Cᵢ.",
    "compute": "Start with the two full cliques. For each of their 252 order interleavings and each choice of marked anchors, only 16 cross edges are unfixed. From the 210 six-sets tabulate the minimal cross-edge sets that would complete a blue AP₆. Glue these tables for all clique pairs using one shared vertex order. Require a private red-K₅ witness for each blue cross edge, then check all mixed AP₆ and red K₅ constraints. Minimize across both budgets, not separately: a nonminimal 90-edge avoider reduces to an 89-edge one. A checked exhaustion of both proves R=25; a surviving 25-vertex mask instead confirms R=26 for this instance."
  }
}
