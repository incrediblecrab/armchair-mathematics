[
  {
    "idea": "Test whether maximum insertions drain one degree faster than the preceding degree replenishes it. Start with the unclosed diagonals m=n=18,…,44, where the longer row has just one extra insertion position.",
    "why": "Inserting the maximum either preserves the LIS or raises it by one. Counting both outcomes exactly can detect a loss across all splits of a degree, rather than a negative contribution from one split.",
    "compute": "Build rows through 45 by RSK hook sums. Let A_t(k)=Σ_{i≤k}P_{t,i} and B_t(k)=(t+1)A_t(k)−A_{t+1}(k), the exact count of insertions raising k to k+1. Write B_t(x)=Σ_k B_t(k)x^k, S=P_{m−1}P_n and J=P_{m−1}B_n−B_{m−1}P_n. With subscripts denoting coefficients, D=(n−m+1)S_d−(J_d−J_{d−1}). Check every residual degree on those diagonals and every residual triple with 14≤n≤17.",
    "progress_signal": "Rank by the exact ratio (J_d−J_{d−1})/((n−m+1)S_d). Above 1, report the triple and both original product coefficients. A maximum at most 1 closes every remaining case with n≤300."
  },
  {
    "idea": "On the diagonal m=n=N, test a growing top distance r≈2√N rather than another fixed r.",
    "why": "The leading hook estimate Q_a(N)≈N^(2a)/a! puts the largest contributions near a=r/2. At a≈√N, the falling-factorial correction in binom(N,a)² is already order one, while the leading prediction for the relative difference of the two full products is only r/N².",
    "compute": "Take L=18,…,36, |N−L²|≤L, r=2L−2,…,2L+2 and d=2N−r. For each a≤74, interpolate the known degree-2a polynomial Q_a(t) from its exact values at t=2a,…,4a, taking Q_0=1. This needs existing rows only through 296. Evaluate at N−1,N,N+1 and sum both reversed convolutions over every a=0,…,r.",
    "progress_signal": "Record the minimum exact scaled margin N²D/(r·[x^d]P_N²) for each L. The leading prediction is 1; a decline toward zero identifies a scale to extend. Only a negative full D certifies failure."
  },
  {
    "idea": "Off diagonal, test degrees where two neighboring LIS allocations exchange dominance while the short and long rows lie on opposite sides of k=t/2.",
    "why": "The marked-subsequence count W(t,k)=binom(t,k)²(t−k)! has growth ratio W(t+1,k)/W(t,k)=(t+1)²/(t+1−k), whose monotonicity in t changes near k=t/2. At an allocation crossover, the shape-dependent correction from marked subsequences to actual LIS counts can change which split carries the most weight.",
    "compute": "Take 301≤n≤320, n−m in {24,48,72}, and i=floor(m/2)+1,…,floor(m/2)+4. Choose the least positive j with (m−i)j²≥(i+1)²(n−j+1): this is exactly where the marked split (i+1,j−1) overtakes (i,j). Keep j<n/2 and test d=i+j−1,i+j,i+j+1. Reconstruct actual Gessel/Toda rows with CRT modulus product exceeding 321!, then compute both integer product coefficients using every split.",
    "progress_signal": "Track the minimum actual ratio [x^d](P_{m−1}P_{n+1})/[x^d](P_mP_n) across each crossover. Below 1 gives the certificate; a switch of the dominant split alone does not. Existing evidence favors positivity."
  }
]
