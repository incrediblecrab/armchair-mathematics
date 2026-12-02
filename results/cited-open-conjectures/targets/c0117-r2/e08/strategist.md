[
  {
    "idea": "Look for a reversal in the ordering of insertion rates. This gives a necessary-condition screen that can rule out an entire length block without treating a negative split as evidence.",
    "why": "Write h_s(k)=(p(s+1,k)−p(s,k−1))/p(s,k) on support, extended constantly beyond k=s. Put u=m−1, v=n. For i<j, let w=p(u,i)p(v,j) and w'=p(u,j)p(v,i). After cancelling the x terms, the combined contribution of (i,j) and (j,i) to D is w[h_v(j)−h_u(j)]+w'[h_v(i)−h_u(i)]+(w−w')[h_u(j)−h_u(i)]. Thus a failure requires either an insertion-rate reversal in size or width, or a reversal of the width odds w≥w'.",
    "compute": "Build exact Gessel/Toda rows through size 129. For s≤128 check adjacent size and width inequalities for h by cross-multiplication, and check p(s,k)p(s+1,k+1)≥p(s,k+1)p(s+1,k) for adjacent rows. Adjacent odds inequalities compose on the triangular support. If a check fails, locate the affected paired contributions and compute full A,B in the open region.",
    "progress_signal": "A clean table certifies every n≤128, including untested degrees above 41; the equal-width term uses only monotonicity in size. A failed ordering is only a locator: report a counterexample only with (m,n,d,A,B) and A<B."
  },
  {
    "idea": "Test a mixed-curvature band at fixed total length T: the short side has already entered a log-concave width column while the long side is still in a log-convex one.",
    "why": "Across all size-s permutations, the count of marked increasing k-subsequences has consecutive-size ratio (s+1)²/(s+1−k), which turns near s=2k. This suggests looking near d=T/2 with a noncentral gap, not near the usual LIS scale. The marked count is only a locator; the hypothesis concerns a whole band of exact-width mass, not one negative summand.",
    "compute": "Take T=288,320,352, g=n−m of matching parity between √T and 3√T, and |d−T/2|≤√T. From exact rows through size 205 compute L_s(k)=p(s−1,k)p(s+1,k)−p(s,k)². For each triple sum the weight p(m,i)p(n,d−i) over splits with L_m(i)<0<L_n(d−i). Compute full A,B throughout the grid and separate triples where this mixed band carries at least B/2.",
    "progress_signal": "Compare the minimum exact A/B inside and outside the majority-mixed class. A<B gives the certificate; if even a majority of mixed-curvature mass does not depress the minimum, that weighs against this mechanism."
  },
  {
    "idea": "Probe the moving-deficit regime r≈2√m on the diagonal, where the leading positive margin is tiny and the fixed-deficit approximation is nonuniform.",
    "why": "Keeping only the leading term b_j(s)≈s^(2j)/j! predicts A/B=(1+1/m²)^r. But the dominant splits have j near r/2, and the falling-factorial correction in the first-row hook formula becomes order one when j²/m is order one. The existing evidence favors positivity; this tests where the leading-term argument alone is least informative.",
    "compute": "Use m=n in {192,384,768}, every r=34,…,40, and d=2m−r. Enumerate each partition μ of j≤40 once. For s=m−1,m,m+1 accumulate b_j(s) from squared hook dimensions of (s−j,μ), then compute the two complete deficit convolutions. All shapes are valid since s≥2r.",
    "progress_signal": "Record the exact rational m²(A−B)/(rB) across the three length scales; the leading prediction is near 1. A negative value supplies an explicit witness with its integer A,B. Values staying near 1 despite the hook corrections favor positivity in this regime."
  }
]
