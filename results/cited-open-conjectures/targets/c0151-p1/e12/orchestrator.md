{
  "action": "deepen",
  "reason": "The ten-cell exclusions concern maximizers on fixed supports. Test whether a promising core improves when a new cell gets both its own neighborhood and its own Gram vector. For each neighborhood, a convex test decides whether this extension can certify a crossing with the old witness held fixed.",
  "hypothesis": {
    "idea": "Start from unequal-weight, triangle-containing cores on 10–15 cells. Enumerate triangle-free subsets N as neighborhoods of one new independent cell. This preserves clique number exactly 3.",
    "why": "Unlike rewiring an existing vertex, the new cell need not reuse any existing Gram vector. Optimizing its mass analytically separates a genuine finite crossing from a merely positive first derivative.",
    "compute": "Take rational masses w summing to 1 and rational Gram vectors u_i. Set K_ij=u_i·u_j, f=Σw_iw_j(2A_ijK_ij−K_ij²), and c=4/9. For N and a new vector y, put Z=2Σ_{i∈N}w_i(u_i·y)−Σ_i w_i(u_i·y)² and D=||y||⁴. Adding mass x before renormalizing gives the exact lower witness (f+2xZ−x²D)/(1+x)². For f≤c, some x>0 crosses exactly when Z−c>√((c−f)(D+c)). The left side is concave in y and the right side convex. Solve numerically, rationalize y, then check Z>c and (Z−c)²>(c−f)(D+c) exactly. On success take x=(Z−c)/(D+c) and clear mass denominators for an explicit graph. If no extension crosses, use the same test at a lower target to select improving seeds for a second cell."
  }
}
