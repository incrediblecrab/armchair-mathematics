[
  {
    "idea": "A moderate row, 51 ≤ n ≤ 150, first fails after the fourth iteration because one index loses log-concavity faster than its neighbors.",
    "why": "For a positive row let q_i = a_{i-1}a_{i+1}/a_i². After applying L, the new ratio is q_i²(1-q_{i-1})(1-q_{i+1})/(1-q_i)². An isolated q_i close to 1 can therefore push the new ratio above 1 even when every current ratio is below 1.",
    "compute": "Multiply Bornemann’s exact probabilities by n! to obtain each integer row. Apply L with zeros outside 1,…,n, checking every entry through depth 12. Stop early if a nonnegative iterate satisfies a_i² ≥ 3a_{i-1}a_{i+1} everywhere: this bound is preserved by L and certifies all later depths.",
    "progress_signal": "For a failure at (n,k,s), save the original radius-s window and the exact neighboring triple A,B,C at depth s−1 with B² < AC. Otherwise distinguish rows certified for all depths from rows merely checked through depth 12."
  },
  {
    "idea": "A low-order failure lies in a narrow part of the Tracy–Widom scaling window that some lattice positions miss.",
    "why": "On a fine mesh of spacing h, L applied to samples of a smooth density g has leading term h²((g′)²−gg″). Even if that expression is positive, it need not itself be log-concave. Shifting the mesh by half a site tests whether a narrow sign change was missed.",
    "compute": "For m = 16, 24, 31, test both n = m² and n = m² + floor(m/2); the latter shifts 2√n by approximately half a site. From the exact probability table, take integer counts at every k with −5 ≤ (k−1/2−2√n)/n^(1/6) ≤ 6, plus six neighbors on each side. Apply L through depth 6, dropping one site at each end per step rather than padding the window with zeros.",
    "progress_signal": "Track the scaled location of the weakest three-term inequality at each depth across paired rows. A recurring location narrows the search; only a negative integer iterate at a specified (n,k,s), reproducible from its original window, certifies failure."
  },
  {
    "idea": "Beyond the tabulated range, a failure occurs far to the right of the mode, near k = (2−√2)n.",
    "why": "The expected number of increasing k-subsequences is b_k = binom(n,k)/k!. Its logarithmic curvature log(b_k²/(b_{k-1}b_{k+1})) is approximately 2/k + 1/(n−k), minimized near this k. That identifies a candidate for weak curvature without assuming b_k equals the LIS probability.",
    "compute": "For n = 1024, 1536, 2048, take 24 sites on either side of floor((2−√2)n). Write d=n−k. Throughout these windows k ≥ (n−1)/2, so summing Goulden’s formula in Bornemann’s footnote 24 by Vandermonde gives the exact count P_{n,n−d} = Σ_{j=0}^d (−1)^(d−j) j! binom(n,j)² binom(2n−2j−1,d−j). Evaluate this single sum with integers, then apply L on shrinking windows through depth 12.",
    "progress_signal": "If a site’s curvature ratio reverses direction toward failure, prioritize neighboring n at the same k/n. The certificate is the explicit (n,k,s), the single-sum counts on its radius-s window, and the exact negative center after s iterations—not the curvature of b_k."
  }
]
