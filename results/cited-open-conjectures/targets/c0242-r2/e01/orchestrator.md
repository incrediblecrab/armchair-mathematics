{
  "action": "team",
  "reason": "A deficit of at least four imposes four exact moment equations. Reflection cancels two of them automatically, but an independent unrestricted search avoids assuming a counterexample has that symmetry.",
  "hypothesis": {
    "idea": "Test three possibilities in parallel: a reflection-symmetric profile, an asymmetric profile at small n, and a sparse family of reflected layers at larger n.",
    "why": "For n ≥ 4, set M_r = Σ_i (−1)^i binom(n,i)(2i−n)^r F(i). Deficit at least four is equivalent, for nonconstant F, to M_0 = M_1 = M_2 = M_3 = 0. If F(i) = F(n−i), pairing layers cancels every moment with n+r odd.",
    "compute": "1. Search reflected layer pairs by meet-in-the-middle on the two surviving integer moments. 2. Search unrestricted profiles in increasing n using all four equations, fixing F(0)=0 by complementation and excluding the zero profile. 3. Set n=2m+ε and enumerate small sets of reflected layers at fixed offsets from m. Divide the two surviving moments by binom(n,m) to obtain rational functions of m; test their common integer roots in the valid range. For any hit, report the support and certify the exact degree as the largest k with Σ_{i=0}^k (−1)^(k−i) binom(k,i)F(i) nonzero."
  }
}
