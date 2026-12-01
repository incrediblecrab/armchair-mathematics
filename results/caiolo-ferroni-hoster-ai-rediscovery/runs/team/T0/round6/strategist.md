[
  {
    "id": "H1",
    "idea": "Test the varying-direction fibers against a control with the same fiber sizes and offsets but a single direction.",
    "why": "In the control, all ambient lines carrying thin fibers share a point at infinity. Varying their slopes removes that incidence without adding or deleting columns. This tests a mechanism absent from the solved two-hyperplane mask. The existing exact evidence favors the conjecture.",
    "compute": "For q=3,5 and every S⊆F_q×, take the column (0,0,0,0,1) and columns (z,bz+c²,1,b,c) for b≠0 and c,z∈F_q. For b∈S and c=b², replace the first two coordinates by all of F_q². In the matched control replace bz+c² by c² on thin fibers. Cache ambient subspace incidences; for each mask retain a subspace only if its surviving columns span it. Count flags and compute G=A+Bt+Ct² by Theorem 4.9.",
    "progress_signal": "Compare the exact ratios B²/(4AC) within matched pairs. A ratio below 1 is decisive: publish q, S, H*=(1+x)^4 G(x/(1+x)^2), and the negative integer discriminant, checking H* by flat recursion. A consistent decrease that stays above 1 justifies a targeted q=7 run, not a counterexample claim."
  },
  {
    "id": "H2",
    "idea": "Change only the hyperplanes of a rank-five matroid while keeping its points, lines and planes fixed. Allow hyperplanes of equal size but different internal line structure.",
    "why": "In the direct sum of lines of sizes 3,3,4,4, a seven-point set can consist of two whole three-point lines and one point, or one whole four-point line and three points from distinct other lines. Promoting either set to a hyperplane changes different flag counts. The size-only penalties that excluded paving matroids cannot distinguish these choices.",
    "compute": "Let ρ be rank in U(2,3)⊕U(2,3)⊕U(2,4)⊕U(2,4). Pack proper parent flats H of ρ-rank 5–7 subject to ρ(H∩J)≤3 for distinct choices. Keep all parent flats of rank ≤3; use the packed sets and every uncovered parent rank-four flat as hyperplanes, then adjoin the top. This is a rank-five erection: each parent rank-four flat has exactly one hyperplane owner. Precompute each block's change to (A,B,C) relative to the empty packing. The changes add because only flags ending at a hyperplane change. Scan all packings of at most three blocks.",
    "progress_signal": "A packing with B²−4AC<0 gives an explicit matroid; reconstruct its quartic independently from the stated flats. If none fails, try certifying all packing sizes: at a rational s<0, maximize the additive G(s) over fractional block weights y_H≥0 with Σ_{H⊇F} y_H≤1 for every parent rank-four flat F. A negative rational upper bound separates the two roots for every packing, not just the triples."
  },
  {
    "id": "H3",
    "idea": "Test rank-nine matroid free products in both orders, so the same two factors put their short circuits at different ranks of the flat lattice.",
    "why": "Unlike a direct sum, a free product lets unused rank on the left absorb nullity on the right, but not conversely. The flag formula distinguishes early from late ranks. Reversing the factors therefore tests whether that asymmetry can destroy real-rootedness of a gamma quartic, where even a positive discriminant can miss two conjugate pairs.",
    "compute": "Take P to be AG(3,2) or the cycle matroid of a four-cycle with a hub. Take Q to be the cycle matroid of K3,3 or the triangular prism, including their single-edge deletions up to isomorphism. For P□Q tabulate r(X∪Y)=r_P(X)+r_Q(Y)+min(r(P)−r_P(X), |Y|−r_Q(Y)) for X⊆E(P), Y⊆E(Q); repeat with factors reversed. Each table has at most 2^17 entries. Extract flats, compute H* by Propositions 4.6–4.7, and use exact Sturm counts on the square-free part of G.",
    "progress_signal": "Fewer distinct negative roots than the degree of the square-free part certifies a nonreal pair, since G has positive constant and nonnegative coefficients. Report the ordered factors, any deleted edge, the exact degree-eight H*, and the Sturm variations; cross-check by Theorem 4.9. If both orders pass, test whether three rational cuts separate the roots in both orders: such cuts certify every convex combination of those two quartics as well."
  }
]
