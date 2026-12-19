[
  {
    "idea": "Test whether fixed-size corrections reverse two consecutive mass ratios on the right shoulder: 51 ≤ n ≤ 256, b = floor(sqrt(4n)), k = b + q for 3 ≤ q ≤ 9.",
    "why": "The limiting right-tail log-curvature decreases away from the edge. Sampling a log-concave density cannot itself cause a violation, but the exact fixed-size masses have corrections. Sweeping n tests every lattice phase rather than only perfect squares.",
    "compute": "Build one exact table through N = 256 and index 42. From (2.47), F_(j+1) F_(j-1) = F_j (z F'_j)' - z (F'_j)^2, with F_0 = 1 and F_1 = sum_m z^m/(m!)^2. Start at degree N+42 to allow for differentiation. Use truncated series modulo word primes greater than N+42; reconstruct P_(n,j) = (n!)^2 [z^n](F_j-F_(j-1)) by CRT once the prime product exceeds N!, since 0 ≤ P_(n,j) ≤ n!.",
    "progress_signal": "For each q and lattice-phase quartile, retain the smallest exact ratio R = P_(n,k)^2/(P_(n,k-1)P_(n,k+1)) by cross-multiplication. Only R < 1 is a counterexample: report n, k, the three integer counts, and their signed difference of products."
  },
  {
    "idea": "Test the left-side crossover where taking differences of cumulative counts could destroy log-concavity. Use 12 ≤ k ≤ 24, 51 ≤ n ≤ 256, 4n > k^2, and 4k^3 ≤ (4n-k^2)^2 ≤ 16k^3.",
    "why": "This selects the paper's saddle scale 1/2 ≤ Delta^2/(2k) ≤ 2, where the preceding cumulative count cannot be assumed negligible. Unlike the lattice-phase hypothesis, this mechanism predicts a measurable loss of curvature specifically when converting cumulative counts to masses.",
    "compute": "Reuse the exact series table. At fixed n set A_j = (n!)^2 [z^n]F_j and M_j = A_j-A_(j-1). Compare R_A = A_k^2/(A_(k-1)A_(k+1)) with R_M = M_k^2/(M_(k-1)M_(k+1)) using integers.",
    "progress_signal": "R_M < 1 ≤ R_A isolates the proposed mechanism and the three M values certify the counterexample. If no sign flips, retain the smallest R_M and its paired R_A to show exactly how close differencing came."
  },
  {
    "idea": "Test the first appearance of a second-row correction: k = 26,...,64 and n = 2k+2+d for d = -2,...,8.",
    "why": "At n = 2k+2 the rectangle (k+1,k+1) first contributes to the Charlier surrogate U_(n-k) but not to P_(n,k). The analogous correction for k+1 starts two sizes later. This gives a specific shape and an asymmetric change to the three counts.",
    "compute": "For j = k-1,k,k+1 compute U_(n-j) by (3.14)–(3.16). By (3.15), subtract the squared hook-length dimensions of shapes (j+1+b,j+1,mu), where b ≥ 0 and mu partitions n-2j-2-b with largest part at most j+1. A negative remainder gives no shapes. This is exhaustive: n < 3(j+2) rules out every straightening term of index at least three, and every tail mu has at most ten cells.",
    "progress_signal": "Compare the signed minor before and after the subtraction at each offset d. A nonnegative surrogate minor turning negative identifies the second-row correction as decisive; the certificate uses the three corrected counts, never the surrogate alone."
  }
]
