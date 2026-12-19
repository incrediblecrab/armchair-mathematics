{
  "action": "deepen",
  "reason": "The peak-shift and drifting-edge tests sampled isolated indices. An exact sweep of consecutive k can detect a one-index violation that both tests would miss, using the cumulative counts already computed.",
  "hypothesis": {
    "idea": "Test whether the LIS mass ratios P(n,k+1)/P(n,k) ever increase between the peak and the proved right tail.",
    "why": "An increase is exactly a counterexample. Positive margins at selected k do not rule one out at an intervening index.",
    "compute": "For every n≤512, scan all interior k not covered by the reported Lemma 3.8, prioritizing 2√n<k<1+√(15n). Difference four consecutive exact cumulative counts to obtain the three masses and compute D on integers. If D<0, report n, k, the three masses and D, and independently verify the counts by coefficient extraction from the Bessel determinant. If none fail, report the covered range and the pair minimizing D/P(n,k)² by exact cross-multiplication."
  }
}
