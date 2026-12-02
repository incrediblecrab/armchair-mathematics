[
  {
    "idea": "Test (i) on complete graphs with a maximum matching removed: type (2^r,1^(N−2r)), r=floor(N/2), for 11≤N≤160.",
    "why": "The missing edges give an additive perturbation of a known line-rooted polynomial. Taking a maximum matching makes the perturbation as large as possible while keeping its Ehrhart polynomial explicit.",
    "compute": "Put d=N−1, A_d=H_{K_N}, and C_d=H_{Cr_d}. Then H=A_d+(r/2)(C_{d−2}−C_d). Indeed, at dilation s and total positive mass m≤s, a forbidden pair violates its part bound exactly when its absolute mass exceeds s. Two pairs cannot both violate it. For one pair, choosing its orientation leaves the other N−2 coordinates with L1 norm at most 2m−s−1, giving the correction series 2t(1+t)^(d−2)/(1−t)^(d+1). Use Examples 3.3 and 3.5 to evaluate F(y)=i^(−d)H(−1/2+iy) and its first two derivatives at y=j/32, 0≤j≤128, by exact recurrence.",
    "progress_signal": "Report N, j, and the exact negative value of F′(y)^2−F(y)F″(y), if found. This quantity is nonnegative for every real-rooted polynomial, so one rational evaluation certifies failure of (i)."
  },
  {
    "idea": "Test (ii) at and just off a bipartite tie: (m+e,m) versus (m+e−1,m), for 6≤m≤30 and e=0,1,2.",
    "why": "Here the two parts impose comparable constraints. A root can cross a root of the deletion polynomial without either polynomial losing line-rootedness, so testing (i) alone would miss the failure.",
    "compute": "Let B_a(s,h) count integer a-vectors of coordinate sum h and L1 norm at most s; tabulate by convolution in norm and sum. In a complete bipartite graph, a zero-sum vector belongs to sP exactly when each block has L1 norm at most s. Thus H_{a,b}(s)=Σ_h B_a(s,h)B_b(s,−h). For degree d, interpolate H(s)/(2s+1)^(d mod 2) in s(s+1) from s=0,…,floor(d/2). Rotate both polynomials to the real axis and use square-free factorization and Sturm counts, retaining multiplicities.",
    "progress_signal": "After certifying both polynomials real-rooted in the rotated coordinate, find a rational nonroot q where the number of parent roots below q minus the number of deletion roots below q is outside {0,1}. The pair, q, and the two exact counts certify failure of weak interlacing, even if some roots are shared."
  },
  {
    "idea": "Search heterogeneous multipartitions for a negative centered coefficient, optimizing over all part sizes rather than guessing a single family. Start with 11≤N≤48, at least three parts, and at least two distinct sizes.",
    "why": "If (i) holds, H(−1/2+z) is a positive constant times z^(d mod 2) times a product of factors z²+t_j². Every coefficient must be nonnegative. At fixed N each coefficient is additive in the corrections for individual parts, so its worst partition can be found exactly.",
    "compute": "For a zero-sum vector let M be its total positive mass. Its minimum edge-transport cost is max(M,max_i ||z_i||₁), where z_i is block i: any mass that cannot be matched outside its block costs one extra hop. When M≤s, at most one block can exceed s. Set D_a(p,q)=[x^p y^q](1+x/(1−x)+y/(1−y))^a. The correction for a part of size a is E_a(s)=Σ_{M=0}^s Σ_{0≤p,q≤M, p+q>s} D_a(p,q)D_{N−a}(M−p,M−q). Hence H=H_{K_N}−Σ_i E_{a_i}. Interpolate each E_a as above. For each parity-allowed centered coefficient, use integer knapsack with total size N to maximize the sum of its corrections, retaining the maximizing partition.",
    "progress_signal": "A maximizing partition whose correction exceeds the complete-graph coefficient gives an explicit type, exponent, and negative rational coefficient certifying failure of (i). If none does, the run rules out this particular failure mechanism throughout the searched range, not off-line roots in general."
  }
]
