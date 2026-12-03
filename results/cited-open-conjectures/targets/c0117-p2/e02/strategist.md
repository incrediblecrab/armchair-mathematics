[
  {
    "idea": "Test fixed even degrees d=2k where the equal split (k,k) dominates despite m<n.",
    "why": "For fixed i, P_{s,i} has exponential growth base i². At the equal split, moving one letter from the shorter permutation to the longer one gives no exponential advantage. If (k−1)^m(k+1)^n < k^(m+n), even the strongest competing split has a smaller exponential factor. Unlike the logged m=k+1 search, compensation from neighboring splits can therefore be small.",
    "compute": "Take 2≤k≤5, 50≤m≤250, and m+3≤n≤400 satisfying the displayed integer inequality. Compute columns 1 through 9 through row 401 by Gessel's determinant with CRT modulus product greater than 401!. At d=2k compute both full convolution coefficients L and R, with D=L−R.",
    "progress_signal": "Report (m,n,d,L,R) if L<R. Otherwise report the minimum of mnD/((n−m+1)R) for each k. This scales out the expected fixed-column sign margin, so a raw ratio L/R approaching one is not mistaken for evidence of a crossing."
  },
  {
    "idea": "Test the moving support boundary d=n+h for −2≤h≤2, keeping the shorter row exact and treating n as an unbounded parameter.",
    "why": "The left product loses the short-factor endpoint k=m, but its new long-factor endpoint k=n+1 cannot contribute until d=n+2. The degrees on either side test whether that loss is compensated. Here the total deficit r=m−h is comparable to m, outside the logged certificate requiring m≥2r+1.",
    "compute": "For 18≤m≤36 and each h, cover every n≥2r. Compute P_{m−1} and P_m by squared hook lengths. In the long factor every required deficit j satisfies j≤r, so P_{s,s−j} is a polynomial of degree 2j throughout the ray. Evaluate both full convolutions at n=2r,…,4r using Kauers–Wang recurrence (2) in its proven sector. Interpolate D(m,n,n+h), of degree at most 2r, exactly.",
    "progress_signal": "Nonnegative forward differences at n=2r certify the entire ray. If that test fails, isolate the polynomial's real roots and check whether any negative interval contains an integer n≥2r. Only such an integer, with its exact L and R, is a counterexample; a negative forward difference is not."
  },
  {
    "idea": "Test the bulk at gaps g=n−m of order m^(2/3), where the two typical LIS lengths differ by one fluctuation width.",
    "why": "At this scale 2√n−2√m is of order m^(1/6), unlike the fixed gaps in the log. Inserting a new maximum can raise the LIS by exactly one. A failure occurs if the difference in how the two factors move counts between adjacent degrees outweighs the positive contribution from the g+1 extra insertion positions.",
    "compute": "For 50≤m≤90 set h=floor(cuberoot(m²)) and g∈{h,floor(3h/2),2h}. Put B_d=[x^d]P_{m−1}P_n and test degrees between its exact 1% and 99% quantiles, using total mass (m−1)!n!. From Gessel's cumulative counts form E_s(x)=Σ_k((s+1)u_k(s)−u_k(s+1))x^k; its kth coefficient counts insertions raising LIS from k to k+1. Set F_d=[x^d](P_{m−1}E_n−E_{m−1}P_n). The insertion identity P_{s+1}=(s+1)P_s+(x−1)E_s gives D=(g+1)B_d−(F_d−F_{d−1}).",
    "progress_signal": "Maximize the exact ratio (F_d−F_{d−1})/((g+1)B_d). A value above one identifies a negative full coefficient; report the triple and both integer convolution coefficients. A maximum below one measures how far this mechanism falls short over the tested bulk."
  }
]
