{
  "action": "swarm",
  "reason": "Deficit at least 4 is equivalent to four exact integer moment equations. Reflection cancels two of them in useful families, but an unrestricted search is needed to avoid missing asymmetric profiles.",
  "hypothesis": {
    "idea": "Search unrestricted profiles at small n, reflection-symmetric and reflection-complementary profiles at larger n, and sparse unions of reflected weight pairs beyond the exhaustive range.",
    "why": "For n ≥ 4, set M_j = Σ_k (-1)^k binom(n,k)(2k-n)^j F(k). The four polynomials (2k-n)^j for j = 0,1,2,3 span all cubics, so M_0 = M_1 = M_2 = M_3 = 0 is equivalent to deg q_F ≤ n-4. Under reflection, moment summands for the centered profile 2F-1 pair with a sign determined by n, j, and the reflection symmetry, leaving only two equations.",
    "compute": "Use exact meet-in-the-middle subset sums on the moment vectors, excluding constant profiles. For every hit, report n and the support of F, then independently compute a_r = Σ_{k=0}^r (-1)^(r-k) binom(r,k) F(k). The largest r with a_r ≠ 0 gives the exact degree and certifies the deficit."
  }
}
