[
  {
    "idea": "Prove P by charging a decision-tree query only when its conditional singleton coefficient is positive.",
    "why": "Write L for singletonSum. Let K(f) be the minimum expected charge of an exact coordinate decision tree under uniform input. If node v has reach probability p_v and queries a coordinate with conditional singleton coefficient a_v, then L(f)=Σ p_v a_v and Var(f)=Σ p_v a_v². Dropping negative terms and applying Cauchy gives L(f)≤√(K(f) Var(f)). Even K(f)≤A d logᵇ(d+2) would suffice: apply it to the k-fold composition of an odd seed and take kth roots.",
    "compute": "Formalize the two tree identities by restriction induction. Compute K exactly by minimizing 1[a_i>0]+(K(f₊)+K(f₋))/2 over coordinates, starting with all four-bit tables and then the available cubic gates. Test whether degree and the number of surviving top-degree monomials together pay for charged queries.",
    "progress_signal": "A verified one-sided tree inequality gives a dimension-free sufficient criterion. A table with K>d would reject the sharp charge budget without rejecting the weaker polylogarithmic budget."
  },
  {
    "idea": "Construct a not-P seed by gluing two odd gates along a parity comparison, harvesting a singleton without increasing the degree cap.",
    "why": "On fresh sign t, take F=G when t=x_i and F=H otherwise. For odd parents of degree at most odd d, F has degree at most d exactly when G and H agree on every degree-d coefficient avoiding i: the only upward shift is multiplication by t x_i in (G−H)t x_i/2. Yet 2L(F)=L(G)+â_i(G)+L(H)−â_i(H). Thus different parents can supply the two maxima. Two distinct dictators already give three-bit majority this way.",
    "compute": "Start with odd tables on at most five bits, embed parents on overlapping coordinate sets, and bucket by their degree-five coefficients avoiding i. Within each bucket maximize L+â_i and L−â_i independently; reconstruct the best child without scanning all pairs. Iterate promising distinct children, treating pruning as heuristic.",
    "progress_signal": "An explicit child with L²>5 and L>0 can be checked by an integer Walsh transform and amplified. Before a crossing, record the parent tables and exact gain over both parents so the construction is reproducible."
  },
  {
    "idea": "Turn the thirteen-bit quintic search into an exact short-vector problem in Fourier coefficients, with no truth-table variables.",
    "why": "Use integers a_S=16 f̂(S) on levels 1,3,5. Impose Σa_S≡16 mod 32 and, for every T of size 1 through 4, impose Σ_{S⊇T}a_S≡0 mod 2^(5−|T|). Expanding each character in zero-one coordinates shows these congruences make the inverse Walsh polynomial odd-integer-valued everywhere. Consequently Σa_S²≤256 forces Booleanity by Parseval: every squared value is at least one and their average is at most one.",
    "compute": "Start with level sums (36,−72,52) and singleton vector consisting of ten 3s and three 2s. Its squared cost is 102; the other two level sums cost at least 124, leaving only 30 units of slack. Enforce the even-incidence constraint at every four-set first, then the stronger lower-set moduli. Branch next over sorted singleton vectors rather than assuming permutation symmetry of the gate.",
    "progress_signal": "A feasible vector directly reconstructs an odd gate with L=9/4>√5. A certified minimum above 256 excludes the specified branch; covering all singleton vectors and all five profiles would exclude thirteen-bit odd quintic seeds."
  }
]
