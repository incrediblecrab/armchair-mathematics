{
  "action": "deepen",
  "reason": "The unequal-size scan found its narrowest shoulder margin at (49,50), but the diagonal search tested only four fixed degrees. The priority is to test full coefficients where the degree grows with n and the two sizes differ by at most a few steps.",
  "hypothesis": {
    "idea": "A sign reversal may occur on or just above the diagonal, at a degree that moves with the LIS distribution rather than remaining fixed.",
    "why": "On the diagonal the factorial growth advantage is only (n+1)/n. The observed upper-shoulder effect erodes that advantage; the open question is whether it ever erases it.",
    "compute": "For 18 ≤ n ≤ 256 and m=n−j with 0 ≤ j ≤ 4, test every degree 3 ≤ d ≤ min(m+n−1, floor(4√n)+16). Compute exact cumulative LIS counts by Gessel's determinant through size 257 and LIS cutoff 79; difference adjacent cutoffs to obtain P_{s,k}. This suffices because every split of d uses k ≤ d−1 ≤ 79. Evaluate the full integer convolution D(m,n,d). Independently recompute any negative coefficient and report both product coefficients; if none is negative, report the smallest exact interior product ratio and its location."
  }
}
