[
  {
    "idea": "Test the odd-size boundary slice i=0 after one large final block. Take M=(π,R), where π ranges over the 12 distinct orderings of (4,2,1,1) and R is odd, 15≤R≤127.",
    "why": "Here ee=0 exactly. Each monomial of the eight-node prefix contributes on a different interval of oe values. A large final block tests whether the sum of these shifted contributions loses real-rootedness; the one-label Chebyshev argument does not cover that sum.",
    "compute": "Compute the prefix polynomial by E_r. For N=8+R and 0≤j≤(N−1)/2, put B=2j+1 and C=N−2j. A prefix monomial x^a y^b z^c of weight w contributes w·binom(C+h−1,h)·binom(B+k−1,k)·(1−4hk/(BC)) to [t^j], where h=(B−a−b)/2 and k=(C−a−c)/2; skip invalid h,k. This follows by setting x=0 in the insertion equations: U=uVW, V=y/(1−u²W²), W=z/(1−u²V²), followed by bivariate Lagrange inversion. Thus no large three-variable table is needed.",
    "progress_signal": "For a hit, publish π, R, the coefficient vector, and a Sturm count on S/gcd(S,S′) strictly below its degree. A full pass excludes the stated grid, not all large final blocks."
  },
  {
    "idea": "Test whether one final singleton mixes two real-rooted neighboring slices into a non-real-rooted slice. Use a prefix of k identical blocks of size r, with 3≤r≤6, 2≤k≤12, and even kr=2m≤60.",
    "why": "The singleton does not act on a slice in isolation. Its output has two summands from adjacent ee slices with a prescribed weight. Real-rootedness of either summand alone does not control their sum, and a failure can be traced to the exact insertion that caused it.",
    "compute": "Compute the prefix slices f_i by iterating E_r, reusing each prefix for the next k. For 1≤i≤m−6 the actual slice after the singleton is P=(2i+1)f_i+2[(m−i+1)f_{i−1}+(1−t)f′_{i−1}]. This is coefficient extraction from the even-to-odd update F↦F+2X(∂X+∂Y+∂Z)F. Run square-free Sturm counts on P and, for any hit, on its two summands separately.",
    "progress_signal": "A deficient count for P gives the explicit witness (r,…,r,1), i, and its exact coefficients. Full counts for both summands would identify mixing as the cause. Failure at a freely chosen mixing weight does not count."
  },
  {
    "idea": "Test the odd sextic slice on two entire families with a dominant middle block: M=(q,4q,2q) and its reverse, q=2n+1, n≥1, i=(7q−1)/2−6.",
    "why": "All three multiplicities grow, so changing the order changes how many y,z factors are present before the largest insertion. The sextic slice is governed by a cubic γ-polynomial rather than the quadratic covered by the quartic certificates. A sign test can decide both families without guessing a cutoff.",
    "compute": "Use the log’s transition determinant, retaining only y+z exponent sum ≤14: this sum never decreases and is exactly 14 in the target slice. For n≥7 all block sizes exceed 14 and the admissible states have fixed parity. In a transition from exponent sum 2s to 2v, the x column has degree ≤v−s in n and the other columns have combined degree ≤2v. Across three transitions ending at v=7 this bounds each slice coefficient’s degree by 49. Interpolate from n=7,…,56; check n=1,…,6 directly. Write S=(1+t)^6 g(t/(1+t)^2), isolate the real zeros of disc(g) as a polynomial in n, and test the sign on integer parameters, handling zeros and degree drops directly.",
    "progress_signal": "A negative cubic discriminant at an integer n gives a hit; publish the order, n, seven slice coefficients, and square-free Sturm count for S. If no integer sign interval or exceptional point fails, γ-positivity and the cubic test exclude both families for every n."
  }
]
