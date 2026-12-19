{
  "reduction": "No counterexample is certified. The first size not excluded by González-Jiménez–Xarles's verified range is N=53, not a known failure. Let b_m=(r_m²−1)/24, where r_m=3m−1 for even m and 3m−2 for odd m. This is the zero-based index of the mth benchmark square, so Q(b_m;24,1)=m−1. For any m distinct roots 0≤x_1<⋯<x_m, divide out their common gcd and put q=gcd_{i>1}(x_i²−x_1²), W=(x_m²−x_1²)/q. This q is the largest possible common difference for these squares, and gcd(x_1,q)=1. Failure is equivalent to finding m≥13 with W<b_m: the certificate is N=b_m, a=x_1², and the m integer indices (x_i²−a)/q. At the first possible multiplicity, m=13, the exact target is 52≤W≤56, since Q(52)=12 and b_13=57. A failure at N=53 requires W=52 exactly. Zero offers no shortcut: x_1=0 forces normalized q=1 and W≥(m−1)².",
  "extreme_profiles": "The deciding scale is W~C m^δ: δ<2 wins, δ>2 loses, and at δ=2 the boundary is C=3/8; at equality use the exact b_m. More precisely, with u=x_1/(m√q) and h=(x_m−x_1)/(m√q), the test is h(2u+h)<b_m/m². For a fixed primitive modulus, let R be the number of roots of the square residue modulo q. Then m≤R+(R/√q)√W. CRT gives a unique maximum R/√q=8/√24 at q=24 and a unique runner-up 16/√120 at q=120: each odd prime power p^e contributes 2/p^(e/2), and the 2-part peaks at 8. Thus away from 24 a win requires R>(1−2/√5)m. An abundance of CRT roots alone, however, substantially understates the required rank.\n\nIn fact any unbounded sequence of wins needs at least m−O(1) distinct prime factors and log q≥(1−o(1))m log m. Here is the rank argument. Set D=q/gcd(q,2), k=ω(D), P=log D and L=x_m−x_1. Each root has a sign ± relative to x_1 at each prime power p^e exactly dividing D (dropping one factor of 2 makes this valid also at 2). Weight that sign coordinate by √(log(p^e)/P), giving a unit vector v_i. Equal-sign factors divide x_j−x_i; opposite-sign factors divide x_j+x_i. First, k→∞ by the bound on R. If m≥8k, partition into disjoint blocks of 8k roots. Since L<m√q, one full block has width H≤16k√q. The product d of the three largest prime-power factors of D is at least of order k³, hence d>H²/D eventually. At least k roots of the block agree on those three signs. After removing the three coordinates, their pairwise dot products are at most log(H²/(Dd))/P<0, impossible for k vectors in dimension k−3 (at most dimension plus one vectors can be pairwise obtuse). Thus k is at least of order m.\n\nFor the sharper bound, some pair has dot product ≥−1/(m−1), by squaring the sum of the unit vectors. Equal-sign divisibility then gives L≥D^(1/2−1/(2(m−1))). Also x_m+x_1<qb_m/L. Applying both divisibilities to every pair gives |v_i·v_j|≤1/(m−1)+(4 log m+O(1))/P for i≠j. Since P≥log(k!) is at least of order m log m, these dot products are O(1/m). The Gram matrix G therefore has rank ≥tr(G)²/tr(G²)≥m−O(1), proving the claim. In particular L and x_m must both be q^(1/2+o(1)). The extreme target is thus roughly m mutually near-orthogonal sign patterns whose actual integer roots also pass the strict width test; the sign patterns alone are not a certificate.",
  "families": [
    {
      "idea": "Exact boundary: q=24, with the starting square allowed to slide.",
      "why": "This attains the critical width coefficient 3/8 and resolves the finite-size sign at that coefficient.",
      "compute": "Roots are 1,5 modulo 6. In each starting phase the earliest block minimizes width. Starting at 1 gives W=b_m; starting at 5 adds m/2−1 for even m and m−1 for odd m.",
      "progress_signal": "The minimum deficit W−b_m is exactly zero, never negative. Thus even a shifted window at the optimal modulus cannot win."
    },
    {
      "idea": "Fixed-modulus runner-up: q=120, a=49, with m growing.",
      "why": "It realizes the largest nonbenchmark periodic density, without an unspecified error term in the count.",
      "compute": "For m=4j+i, 1≤i≤4, the mth root is 30j+s_i with s=(7,13,17,23). Read W=((30j+s_i)²−49)/120 directly.",
      "progress_signal": "W−b_m=(3/32)m²+O(m): the best competing periodic coefficient still loses quadratically."
    },
    {
      "idea": "Minimal modulus growth at the necessary rank: q_k=8 times the product of the first k odd primes, a=1, target m=k≥13.",
      "why": "Here log q_k~k log k, matching the necessary leading growth, and there are 4·2^k CRT roots. The missing statistic is how many lie near √q_k rather than near q_k.",
      "compute": "Set N=b_k and count n from 0 through b_k−1 for which isqrt(1+nq_k)²=1+nq_k. This takes O(k²) integer square roots, not an enumeration of 4·2^k residue classes.",
      "progress_signal": "A count ≥k is a certificate against the exact benchmark k−1. Equivalently, the kth positive CRT root must be at most isqrt(1+(b_k−1)q_k)."
    },
    {
      "idea": "Prime-rich deformation of the benchmark with three forced hits: let t be twice the product of the first k odd primes, q=4t(2t+1)(t+1)(3t+1), and a=(t²−2t−1)².",
      "why": "Here q~24t⁴ and a~t⁴, so a/q→1/24. The first three roots, divided by t², tend to 1,5,7; unlike a square rescaling of the benchmark, the progression is primitive.",
      "compute": "The roots at indices 0,1,2 are t²−2t−1, 5t²+4t+1, and 7t²+6t+1. For target m=k≥13, count the remaining hits by exact integer square roots of a+nq for 3≤n<b_k; no factorization of q is needed.",
      "progress_signal": "At least k−3 additional hits certify failure at N=b_k. The limiting ratio and the three forced squares are not evidence of those additional hits unless the integer tests succeed."
    }
  ]
}
