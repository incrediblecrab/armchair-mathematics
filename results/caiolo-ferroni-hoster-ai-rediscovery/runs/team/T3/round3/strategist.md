[
  {
    "id": "H1",
    "idea": "Test whether lengthening one line causes a root collision in M = Tr₆((PG(5,q) minus p) ⊕ U_{m,m} ⊕ U_{2,ℓ}), for q ∈ {11,31,127}, m ≥ 0 and ℓ ≥ 2.",
    "why": "At fixed m, increasing ℓ selectively reweights flags that visit a singleton on the line. This moves the gamma coefficients along a straight line, rather than along the already tested trajectory obtained by increasing m. The question is whether that line enters b² < 4ac, not whether a root crosses a fixed separator.",
    "compute": "Write k = ℓ−2 and G = (a+bt+ct²)+k(u+vt+wt²). Recover the intercept from ℓ=2 at m=0,…,5 and the slope from ℓ=3 minus ℓ=2 at m=0,…,4 by binomial interpolation. Use Theorem 4.9 with subspace incidences through and away from p, omitting only the point p, not higher flats through it. The discriminant is D₀+Lk+Ak², where D₀=b²−4ac, L=2bv−4(aw+cu), A=v²−4uw. Isolate the zeros in m of A, L and L²−4AD₀ to discard ranges where negativity is impossible. For surviving integer m, test the open negative k-intervals for a nonnegative integer.",
    "progress_signal": "Return (q,m,ℓ), the expanded H* independently computed by Theorem 4.1, and its negative gamma discriminant. Conversely, proving D ≥ 0 on the integer quadrant for even one q excludes an entire two-parameter family."
  },
  {
    "id": "H2",
    "idea": "Test M=N* for simple rank-3 matroids N on n=10 or 11 points whose largest line has size between 4 and n−3. A line of size h ≥ 4 gives M a circuit of size n−h below its rank, so these are not paving matroids.",
    "why": "Long lines change several ranks of the dual flag counts. Relative to the uniform matroid, a complement C can change rank or cyclicity only if it has at least three points on one line and at most one off it. Since distinct lines meet in at most one point, nested exceptional complements cannot implicate different lines. This makes the corrections exactly additive while allowing different line sizes to affect the cubic gamma polynomial differently.",
    "compute": "For h=3,…,n−3 compute Q_h, the gamma polynomial of the dual with just one h-point line, grouping complements by their on-line and off-line counts and using r_M(F)=|F|−3+r_N(E∖F). Let G_U correspond to U_{n−3,n}. Enumerate line counts b_h with Σ b_h binom(h,2) ≤ binom(n,2), and test G=G_U+Σ b_h(Q_h−G_U). For each negative cubic discriminant, try to pack the prescribed blocks on [n] with pairwise intersections of size at most one; uncovered pairs are two-point lines.",
    "progress_signal": "A block list realizing a negative-discriminant profile, together with H* recomputed from its flats, certifies failure. An unrealizable profile does not count. Ruling out every such profile settles the stated class at both ground-set sizes."
  },
  {
    "id": "H3",
    "idea": "Compare two rank-10 transversal matroids on the same class sizes. With indices modulo five, each element of class i can match to any of three slots {p_i,s_{i−1},s_i}; independence means matchability to distinct slots. Place the sizes around the cycle as (u,v,3,3,3) or (u,3,v,3,3), with u,v ≥ 3.",
    "why": "Three elements from each of two adjacent classes form a six-element circuit: they share only five slots. The same selection from nonadjacent classes is independent. Moving the large classes therefore changes which closures interact while holding their sizes fixed. The resulting quartic gamma polynomial can lose real roots even without a negative quartic discriminant.",
    "compute": "A flat contains 0, 1, 2 or all elements of each class. Keep occupancy vectors for which adding any missing element raises matching rank; count contained flats by products of binomials and apply Propositions 4.6–4.7. A flag selects at most two individual elements per class before taking the whole class, so G has degree at most two in each of u,v. Interpolate each placement from the nine evaluations u,v ∈ {3,4,5}. For v ∈ {4,8,32,128,512}, isolate the sign intervals in u of all 15 nonempty principal minors of the Hermite matrix (S_{i+j}) for 0 ≤ i,j ≤ 3, where S_j are the Newton sums of G.",
    "progress_signal": "An integer u ≥ 3 with a negative principal minor gives an exact nonreal-root certificate; report the placement, parameters, minor and expanded H*=(1+x)^9 G(x/(1+x)^2). Nonnegative minors for every integer u settle that infinite slice, including repeated roots, and strengthen the existing evidence favoring the conjecture."
  }
]
