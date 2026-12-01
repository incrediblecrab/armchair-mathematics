[
  {
    "idea": "Test (i) for the balanced bipartite graphs K_{n,n} and K_{n+1,n}, with 6 ≤ n ≤ 32.",
    "why": "Neither part stays small, so the paper’s fixed-small-part results do not settle these families. The two diagonals test both degree parities, including the case without a forced root at −1/2.",
    "compute": "Let B_j(s,h) count integer j-vectors of coordinate sum h and ℓ1 norm at most s. Compute it by B_0(s,h) = 1[h=0] and B_j(s,h) = Σ_{|v|≤s} B_{j−1}(s−|v|,h−v). The bipartite edge hull imposes exactly total coordinate sum zero and ℓ1 norm at most s on each part, so H(s) = Σ_h B_a(s,h)B_b(s,−h). For d=a+b−1, use s=0,…,⌊d/2⌋ to interpolate Q from H(s)=(2s+1)^(d mod 2) Q((2s+1)²).",
    "progress_signal": "Use square-free factorization and Sturm counts, treating zero separately. Fewer than deg Q nonpositive real roots counted with multiplicity certifies a counterexample. Full counts certify (i) for every tested graph."
  },
  {
    "idea": "Test (ii) on a clique with r disjoint edges removed: N ∈ {12,20,32,48,64} and 1 ≤ r ≤ ⌊N/2⌋.",
    "why": "Each missing edge is a part of size two. Deleting a vertex of a largest part takes (N,r) to (N−1,r−1), so this is a legal comparison, unlike Example 4.11. Varying r tests how far the complete-graph interlacing can be perturbed.",
    "compute": "For d=N−1 the Ehrhart numerator is Σ_j binom(d,j)² t^j − 2r t(1+t)^(d−2). Indeed, at total positive mass T≤s a missing pair violates the dilation bound when its absolute masses sum to more than s. Two pairs cannot violate it; for either orientation of one violating pair, the remaining coordinates form an ℓ1 ball of radius 2T−s−1. Convert the numerator to H by the paper’s binomial formula. Set f(y)=i^(−d)H_{N,r}(−1/2+iy) and define g analogously for the child using its own degree. At rational q=j/32, 0≤j≤32N, minimize W(q)=f′(q)g(q)−f(q)g′(q) over admissible integer r; it is only quadratic in r.",
    "progress_signal": "A single tuple (N,r,q,W(q)) with W(q)<0 is an exact certificate: weak interlacing with positive leading coefficients requires W≥0 on the real axis. Nonnegative grid values alone are inconclusive."
  },
  {
    "idea": "Test (i) for a negative centered coefficient caused by several missing cliques together. Optimize over all partitions with at least three parts and largest part at least three, at N ∈ {19,24,31,40,49,60}.",
    "why": "The number of lattice points excluded from the complete-graph polytope is additive over parts. Thus one can find the worst partition for each coefficient rather than guessing which mixtures of part sizes to sample.",
    "compute": "Write p_i,q_i for positive and absolute negative mass in part i, with Σp_i=Σq_i=T. Direct transport costs T, plus the unavoidable excess max(0,max_i(p_i+q_i−T)) routed through another part. Hence at T≤s a part violates membership exactly if p_i+q_i>s, and two violations are impossible. Put A_a(p,q)=[x^p y^q](1+x/(1−x)+y/(1−y))^a. The loss from one size-a part is C_a(s)=Σ_{T=0}^s Σ_{0≤p,q≤T, p+q>s} A_a(p,q)A_{N−a}(T−p,T−q). Interpolate the centered coefficients as in the first test. Since H=H_{K_N}−Σ_i C_{a_i}, an integer knapsack with total size N maximizes the loss for each coefficient and returns the attaining partition.",
    "progress_signal": "Return the partition, coefficient index, and exact negative coefficient of Q. This suffices because all roots on R would give Q a positive leading coefficient and only nonpositive roots, forcing every coefficient to be nonnegative. A nonnegative optimum rules out this particular obstruction for every admissible partition at that N."
  }
]
