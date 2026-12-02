{
  "action": "deepen",
  "reason": "One exact counting formula makes a systematic search over all partitions of each vertex count practical: the correction for a part depends only on its size, not on the other part sizes.",
  "hypothesis": {
    "idea": "Test whether deleting a vertex from a largest part breaks interlacing even when both polynomials still have all roots on R. Search all partitions in increasing vertex count rather than guessing a family.",
    "why": "For a zero-sum lattice vector let M be its total positive mass and L_j its absolute mass in part j. Matching positive to negative units requires exactly max(0,max_j L_j-M) same-part matches, each costing two edges instead of one. Thus membership in sP is equivalent to M<=s and every L_j<=s. When M<=s, at most one part can violate the latter bound, since the L_j sum to 2M.",
    "compute": "Let C_a(u,v)=[z^u w^v](1+z/(1-z)+w/(1-w))^a, zero for negative indices. For n vertices, compute H(s) by summing C_n(M,M) over 0<=M<=s, then subtracting, for each part of size a, the sum of C_a(u,v)C_{n-a}(M-u,M-v) over 0<=u,v<=M<=s with u+v>s. Cache these corrections by (n,a,s) and interpolate exactly at s=0,...,n-1. Transform each degree-d polynomial to P(t)=i^(-d)H(-1/2+it). Compare it with the similarly normalized deletion polynomial Q. Seek a rational t with P'(t)Q(t)-P(t)Q'(t)<0: interlacing with positive leading coefficients forces this expression to be nonnegative, so one exact negative value certifies failure of (ii). Also check flagged off-line roots by exact Sturm counts with multiplicities for (i)."
  }
}
