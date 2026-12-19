{
  "action": "swarm",
  "reason": "Four exact moment equations characterize a counterexample. Reflection reduces these to two equations for symmetric profiles, while a separate unrestricted search avoids assuming a counterexample must have that symmetry.",
  "hypothesis": {
    "idea": "Search for a nonconstant profile F such that M_r = Σ_{k=0}^n (−1)^k binom(n,k)(n−2k)^r F(k) vanishes for r = 0,1,2,3.",
    "why": "For n ≥ 4, these four polynomials in k span the same space as binom(n−k,j) for j = 0,1,2,3. The identity binom(n,k)binom(n−k,j) = binom(n,j)binom(n−j,k) therefore makes moment vanishing equivalent to the top four Newton coefficients vanishing. If F(k) = F(n−k), the moments with n+r odd vanish automatically.",
    "compute": "Run three complementary searches: meet-in-the-middle subset sums on reflected pairs for the two surviving moments; sparse unions of reflected pairs at larger n, looking for exact binomial identities; and unrestricted binary profiles at smaller n using modular pruning of all four equations. Exclude both constants. For every hit, report n, the support of F, and the exact degree from the largest j with Σ_{k=0}^j (−1)^{j−k}binom(j,k)F(k) nonzero."
  }
}
