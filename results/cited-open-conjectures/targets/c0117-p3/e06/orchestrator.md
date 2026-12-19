{
  "action": "deepen",
  "reason": "Target fixed degree rather than another fixed row. Eventual log-convexity of the LIS columns would reduce each degree to a finite search and explain why a negative balanced summand cannot persist at fixed degree.",
  "hypothesis": {
    "idea": "For each fixed k, certify a threshold T_k beyond which P_{t,k} is log-convex in t. At degree d and fixed s=m+n, every product P_{t,i}P_{s-t,d-i} is then log-convex, hence convex, on the interval where both indices exceed the relevant thresholds. Their sum is symmetric in t and s-t, so it decreases toward the midpoint, exactly as required.",
    "why": "Let A_t count permutations with LIS at most k and B_t those with LIS at most k-1. The unitary moment identity gives A_t=E[X^t] for X=|tr U(k)|². Thus H_t=A_t A_{t+2}-A_{t+1}²=E[(XY)^t(X-Y)²]/2 for independent copies X,Y. Its successive ratios are nondecreasing and tend to k^4 for k≥2. Meanwhile the log-convexity determinant for P_{t,k}=A_t-B_t is at least H_t-(k^4+(k-1)^4)R^t, where R=k²(k-1)²<k^4. This yields an exact tail test without estimating asymptotic errors.",
    "compute": "Start at d=4 and work through d=12. For each 2≤k≤d-1, compute exact bounded-LIS counts until H_t>(k^4+(k-1)^4)R^t and H_{t+1}≥R H_t; these two inequalities certify the entire tail. Check earlier column determinants directly to sharpen T_k; k=1 is constant. Symmetric convexity covers m-1≥max T_k. For the remaining m, use the existing fixed-m certificate restricted to this d and convolve exactly below its cutoff. Report the degree range fully settled, or an explicit (m,n,d) with both full product coefficients if a failure occurs."
  }
}
