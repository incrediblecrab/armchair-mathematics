{
  "action": "deepen",
  "reason": "Cut the polygon at the diagonal whose exponent varies. Ptolemy then expresses the full slice as a sum of products of two independently computable wing profiles. This tests whether different summands peak at different exponents without mistaking a failure in one summand for a counterexample.",
  "hypothesis": {
    "idea": "Use two distinct compatible crossing diagonals and asymmetric wings. Fix the exponents so that exactly two Ptolemy allocations contribute, and search for a valley in their sum.",
    "why": "Write z=p(a,b) for the cut. In a hexagonal or octagonal wing, assign alternating signs to vertices, with a positive, and grade p(s,t) by the sum of its endpoint signs. Boundary edges and z have degree zero. Switching a left endpoint factor from p(b,u) to p(a,u) raises its degree by two, so the fixed off-cut exponents determine the total number K of such choices. With two crossing factors of multiplicity one and K=1, only allocations (1,0) and (0,1) survive.",
    "compute": "For crossing factors p(u_i,v_i), use z p(u_i,v_i)=p(a,u_i)p(b,v_i)+p(b,u_i)p(a,v_i). For each surviving allocation k, extract the fixed off-cut coefficients separately in the wings, retaining Laurent polynomials L_k(z), R_k(z) and including all same-wing factors. The exact slice is z^(-2)(L_10 R_10+L_01 R_01). Enumerate hexagon wing tables first, including compatible nonseed factors that do not cross the cut; join tables with different triangulations or fixed exponents, then try hexagon–octagon joins. Check gaps, decreases followed by increases, and B²<AC on the full sum. Recompute any hit directly by Ptolemy in the glued polygon and compare with the singleton expansion in a cluster containing the factors."
  }
}
