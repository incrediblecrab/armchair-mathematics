{
  "action": "team",
  "reason": "Size 14 is the first open degree. Pair an exhaustive search there with two tests that reach larger sizes: one retains every q-degree for a targeted family, and one retains every Schur target but tests only q=1.",
  "hypothesis": {
    "idea": "Test three places a negative coefficient could remain: an untested size-14 shape or degree, a longer Schur target for a resonant two-row shape, or a larger partition whose normalized Schur coefficient is already negative at q=1.",
    "why": "The three-variable calculation cannot see targets of length at least four. Independently, a negative value at q=1 would rule out every possible q-shift, while a nonnegative value would not settle coefficientwise positivity.",
    "compute": "1. Reconstruct the generic Schur arrays for the 115 remaining size-14 shapes and apply the existing finite-m and tail tests to every target. 2. For μ=(10,5), m=4 and μ=(12,6), m=5, use generic vertical Pieri recursion before specializing; test every degree for every dominated λ of length at least four. 3. Screen larger shapes using the q=1 limit: with q=1+u, compute [u^n s_λ]J_μ(X;1+u,(1+u)^(-m)). This is polynomial in m of degree at most n by binomial expansion, so interpolate exactly at n+1 negative m values, where the Jack parameter is positive, then test positive m. Check that lower u-orders vanish. For any negative hit in any branch, independently reconstruct the normalized Schur coefficient from the integral form and report μ, k, λ, the q-shift, and an exact negative scalar coefficient."
  }
}
