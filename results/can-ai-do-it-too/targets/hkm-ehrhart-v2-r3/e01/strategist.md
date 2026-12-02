[
  {
    "idea": "Test (ii) for (q,m,m) versus (q−1,m,m), with m in {4,6,8,10,12,16} and q in {m,m+1,m+2}. Look first at the outermost root.",
    "why": "Example 4.11 shows that adding a vertex can move the outermost root inward, but it adds a singleton. Here the added vertex brings its part to a tie for largest or beyond. An inward move would therefore violate the stated conjecture.",
    "compute": "For a sum-zero integer vector let M be its positive mass and L_B its absolute mass in part B. Its minimum edge-transport cost is max(M,max_B L_B): match across parts, routing the max(0,max_B L_B−M) unavoidable same-part units in two steps. Thus, for dilation s, truncate each factor (1+u/(1−u)+v/(1−v))^a to total degree ≤s, multiply over part sizes a, and sum coefficients [u^j v^j] for 0≤j≤s. Interpolate H exactly and form F(y)=i^(−deg H)H(−1/2+iy) for each graph.",
    "progress_signal": "Give m,q and a rational cut t where the smaller graph has more real roots above t than the larger graph, certified by Sturm counts with multiplicity. Counts 1 versus 0 already certify the outermost-root reversal."
  },
  {
    "idea": "Test (i) on complete graphs with a matching of r edges removed: types (2 repeated r times, 1 repeated N−2r times). Use N in {15,16,23,24,31,32,47,48} and all 1≤r≤floor(N/2).",
    "why": "Each missing edge makes the same additive correction to the complete-graph Ehrhart series. This gives a one-parameter family in fixed dimension: a collision that sends roots off R can be sought across every allowed matching size without recomputing lattice counts.",
    "compute": "Use the numerator h*(t)=sum_j binom(N−1,j)^2 t^j − 2r t(1+t)^(N−3) over (1−t)^N. To derive the correction, note that at most one deleted pair can have absolute mass >s when M≤s. For fixed outside coordinates of absolute mass L, that pair excludes 2 max(0,ceil((s−L)/2)) endpoint assignments. Summing over L gives the displayed correction. Apply the paper’s binomial transform and form F(y)=i^(1−N)H(−1/2+iy).",
    "progress_signal": "Scan rational y for F'(y)^2−F(y)F''(y)<0. This expression is only quadratic in r at fixed N,y, and cannot be negative for a real-rooted polynomial. A tuple (N,r,y) and its exact negative value certify failure; a nonnegative scan alone is inconclusive."
  },
  {
    "idea": "Test (i) in elongated complete bipartite graphs K_(a,b), with b in {6,10,14} and a in {2b,4b,6b,6b+1}. Search for nonreal roots of the squared-coordinate polynomial, not just a sign change at the center.",
    "why": "This probes growing aspect ratio beyond the paper’s proved smaller sides 1, 2 and 3. Two roots on the same side of the center can collide and leave R without changing the sign of the central coefficient.",
    "compute": "Tabulate C_k(s,j), the number of integer k-vectors of norm at most s in l1 and coordinate sum j, by adjoining one coordinate at a time. The transport criterion for two parts reduces to both norms being ≤s, so H(s)=sum_j C_a(s,j)C_b(s,−j). Set d=a+b−1 and e=d mod 2. By reflexivity H(s)=(2s+1)^e Q((2s+1)^2); counts at s=0,...,floor(d/2) determine Q over the rationals.",
    "progress_signal": "Report a,b and the square-free factors’ Sturm counts on (−infinity,0], weighted by multiplicity and including zero separately. A total below deg Q is an exact counterexample to (i); equality rules out that graph, even if it has repeated roots."
  }
]
