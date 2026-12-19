{
  "action": "deepen",
  "reason": "At rank five, m=17 is the first layer above the support of the gapless minor: D=20 gives x-degree 3, but x⁴ divides the determinant. Opening gaps can restore the coefficient. This is a sharper place to look for a sign change than m=12,13, where all gaps are already certified.",
  "hypothesis": {
    "idea": "Test whether every rank-five minor is coefficientwise nonnegative in layers m=14,…,20, starting with m=17.",
    "why": "The Littlewood–Richardson reduction permits I=(0,…,4). For each split u+v=m, the coefficient divided by V(J) is symmetric in the five column indices and has degree at most L=2(m−10). Thus a small set of determinant evaluations determines the coefficient for every gap vector, not just the sampled ones.",
    "compute": "Interpolate the normalized coefficient exactly in the basis det[binom(j_q,k_p)]/V(J), using increasing nonnegative lists K with Σk_p−10≤L. Evaluation at J=K is triangular under componentwise order, with nonzero diagonal. Substitute j_q=q+g₀+⋯+g_q and compute the mixed Newton differences through degree L. If all are nonnegative, the binomial basis certifies every integer gap vector. If a difference is negative, use the recovered polynomial to search for a negative value at integer gaps; verify any hit directly from (8.1) and report I,J and the exact coefficient of x^(D−m)a^u b^v. A negative difference alone is not a counterexample."
  }
}
