[
  {
    "idea": "Search for five non-mirrored selected weights at n=4t², starting with 46≤t≤63.",
    "why": "Deleting the last grid point from a five-weight counterexample leaves a nonconstant profile of deficit at least three. These n pass that necessary test: n−1 is in the known square family. On five ordered weights the Vandermonde kernel has alternating signs, so three weights have one parity and two have the other. The three determine the other two without a fivefold search.",
    "compute": "Skip n with p(n)>n−3. In |k−n/2|≤160 enumerate triples of each parity. Put A_j=Σ C(n,k)k^j over the triple and D=A_0 A_2−A_1²>0. The missing weights must be the roots of D x²−(A_0 A_3−A_1 A_2)x+(A_1 A_3−A_2²): summing this quadratic and x times it against the triple must give zero. Screen modulo 65537 against a table of opposite-parity root pairs in the window; use exact arithmetic if D vanishes modulo 65537. Check surviving five-weight sets with the actual binomial masses.",
    "progress_signal": "Two exact integer roots of the opposite parity, interlacing the triple, are a structural hit. They do not certify the masses. Report a counterexample only with n, the five weights, and the exact vector (M_0,M_1,M_2,M_3)=(0,0,0,0)."
  },
  {
    "idea": "Search dense profiles that are unions of shifted multiplicative cosets modulo a prime just beyond the grid.",
    "why": "Take n=p−c and place a in the omitted interval n<a<p. For p≡1 mod 24, every Boolean mask on the 24 values of (k−a)^((p−1)/24) has a polynomial representative modulo p of degree at most 23(p−1)/24: interpolate the mask on the 24th roots of unity. When this degree is ≤n−4, every mask already satisfies all four moment equations modulo p. Unlike an additive-period construction, this imposes no repeated block or reflection on the grid.",
    "compute": "Use the first 12 primes p>8300 congruent to 1 mod 24, all 2≤c≤12 with p(n)≤n−3, and every omitted a. Accumulate the four moment columns by coset modulo 1000000007. Split the 24 cosets into two groups of 12 and match opposite subset sums, retaining the masks. Recompute every nonconstant match over the integers.",
    "progress_signal": "Vanishing modulo the construction prime is guaranteed and is not evidence. A nonconstant mask surviving the independent modulus merits exact evaluation; p, c, a, the selected root values, and four exact zero moments would certify it."
  },
  {
    "idea": "Allow arbitrary, independently chosen tails around a short-period central block, and decode the tails rather than enumerating them.",
    "why": "A block of period 4 or 6 with equal numbers of ones at even and odd residues has no parity-frequency term. Its full-period template can therefore have moment residuals small enough for tail changes to matter. On an odd grid, reflection separates the first two equations: M_0 determines differences of tail bits, while M_1 determines their centered sums. Neither tail has to be periodic or mirrored.",
    "compute": "Take odd 8193≤n≤8451 with p(n)≤n−3. Set B_k=C(n,k), W_k=(n−2k)B_k. Choose the largest K<n/2 such that, for both sequences, every term through K exceeds twice the sum of its predecessors. Fix each nonconstant parity-balanced period-4 or period-6 mask on K<k<n−K. Pair k with n−k and center F by subtracting 1/2, which leaves all four moments unchanged. Decode the negative core residuals for M_0 and M_1 from k=K down to 0 using weights (−1)^k B_k and (−1)^k W_k. The respective digits are v=F(k)−F(n−k) and u=F(k)+F(n−k)−1. The three residual intervals for digits −1,0,1 are disjoint by the choice of K; reject if none fits, the final residual is nonzero, or |u|+|v|≠1.",
    "progress_signal": "A compatible decoding gives actual tail bits and exact M_0=M_1=0. Record completions that differ from the periodic template and test M_2 and M_3 exactly. A miss excludes every tail assignment for that core, not just a sampled set of repairs."
  }
]
