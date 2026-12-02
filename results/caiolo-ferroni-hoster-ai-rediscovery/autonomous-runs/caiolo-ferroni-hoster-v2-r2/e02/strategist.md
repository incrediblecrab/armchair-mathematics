[
  {
    "idea": "Test paving matroids with one large hyperplane and a tunable number of circuit-hyperplanes.",
    "why": "The two hyperplane sizes change flag counts by different amounts. Every integer step in the resulting family of gamma polynomials is realized by an explicit matroid, so a discriminant sign change can be checked without guessing whether the flag data are realizable.",
    "compute": "Take r=7,8, 14<=n<=20, and B={0,...,h-1} in Z/n with r<h<=n-3. List lexicographically the r-sets S with sum 0 modulo n and |S intersect B|<=r-2. Use B and the first m listed sets as hyperplanes, plus every uncovered (r-1)-set. This defines a paving matroid: distinct listed sets cannot share r-1 elements, since their remaining elements would be equal modulo n. Put D_j=F*_{U(r-1,j)}-binom(j,r-1)F*_{U(r-1,r-1)}, where F* is the dual right augmented polynomial. Propositions 4.6-4.7 give H*=H*_{U(r,n)}+D_h+mD_r: only coatoms change, and each size-j block replaces binom(j,r-1) Boolean coatoms. Evaluate the uniform terms by Proposition 6.9 and sweep every prefix length m.",
    "progress_signal": "A negative cubic gamma discriminant gives a witness (r,n,h,m), its integer gamma coefficients, and its exact discriminant. If none occurs, report the smallest disc(G)/G(1)^4 among full cubics and its parameters."
  },
  {
    "idea": "Test transversal matroids with four overlapping capacity constraints arranged in a cycle.",
    "why": "Large populations on adjacent edges compete for a shared set of slots; populations on opposite edges do not. This changes middle-rank flat incidences without a common gluing flat, and the computation stays small even when a population grows.",
    "compute": "Give vertex i of a 4-cycle a_i slots and edge i=(i,i+1) a class of n_i elements matchable to slots at either endpoint. Independence means matchability to distinct slots. Test a=(1,2,1,3) and (1,3,2,3); independently take n_i in {b_i,4b_i,32b_i}, where b_i=a_i+a_{i+1}. For a count vector c, Hall's theorem gives rank min_I(sum_{i not in I} c_i + sum_{j incident to I} a_j), over all 16 edge subsets I. A flat has each c_i either below b_i or equal to n_i; retain exactly the vectors where adding any available element increases rank. Solve CH*=A using product_i binom(n_i-c_i,d_i-c_i) for the number of type-d superflats over a fixed type-c flat. There are at most 900 candidate flat types per profile.",
    "progress_signal": "For Q=G/gcd(G,G'), a Sturm count on (-infinity,0) below deg(Q) certifies failure, since matroid gamma positivity and G(0)>0 exclude nonnegative roots. Record a, n, G, and the two endpoint variation counts; this also handles repeated roots in rank 9."
  },
  {
    "idea": "Raise the rank of the nonrepresentable Vámos matroid by selectively doubling elements in series.",
    "why": "This retains a Vámos minor while moving its circuit constraints to different ranks. Doubling elements concentrated in one pair versus spread across pairs gives a controlled comparison at the same rank and ground-set size.",
    "compute": "Let V have pairs A,B,C,D, with all four-subsets bases except AB, AC, AD, BC, BD (pair unions). Replace each element e by k_e parallel copies, k_e in {1,2}, then take the matroid dual M. The ranks are 4 through 12. Only 36 profiles are needed after swaps within pairs, A with B, and C with D. Enumerate subsets X directly: if X contains c_e copies of e, then rk_M(X)=|X|-4+rk_V({e:c_e<k_e}). Keep the flats by the single-element rank-increase test. On at most 2^16 masks, use subset sums grouped by flat rank for the lower-interval inversion in Proposition 4.6, then recover H* by Proposition 4.7.",
    "progress_signal": "For any square-free gamma Sturm deficit, publish the eight multiplicities, integer G, and endpoint variation counts, and independently recompute G from flag counts by Theorem 4.9. With no deficit, the 36 profiles exclude every one-or-two-copy choice, not just a sample."
  }
]
