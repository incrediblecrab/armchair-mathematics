{
  "action": "team",
  "reason": "The shoulder ratio fell over nine degrees, but it must return to 1 at the top. The key question is whether it crosses below 1 first. The fixed-deficit results also suggest a way to rule out an entire tail, not just sample it.",
  "hypothesis": {
    "idea": "Test three possibilities in parallel: a late shoulder crossing, nonnegativity at every size for small fixed deficits, and convexity as the two permutation sizes move apart at fixed total size.",
    "why": "The first test directly targets a counterexample. The second could exclude every degree within 16 of the top. The third tests whether the most balanced size pair is always the hardest pair at a given total size and degree.",
    "compute": "1. Reconstruct exact RSK rows through at least size 80 and scan every m≤n and every supported degree, including odd degrees. Compare the two integer convolution coefficients directly; report both for any failure. 2. For each deficit d≤16, compute all mixed forward differences of F(u,v)=D(2d+1+u,2d+1+u+v,4d+2+2u+v−d) at (0,0) through the hook-polynomial degree bound. Nonnegative differences certify the stable quadrant. Cover the missing strip m<d by the existing univariate method, taking P₀=1. 3. On the exact rows, fix N,t and test whether C(s)=[x^t]P_sP_{N−s} has nonnegative second differences. If convexity fails, check the two neighboring first differences directly: only a first difference with the conjecture's wrong sign is a counterexample."
  }
}
