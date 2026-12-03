{
  "action": "deepen",
  "reason": "The evidence favors the conjecture. The most informative remaining finite test is at comparable indices: even at n=193, the exhaustive scan has ended and the larger near-diagonal scan misses gaps greater than eight. Testing every degree there is more likely to reveal a missed sign change than extending the far-tail cutoff.",
  "hypothesis": {
    "idea": "Every coefficient is nonnegative for 193≤n≤512 and 97≤m≤n. Test in increasing n, completing n≤288 first.",
    "why": "This closes two gaps at once: intermediate index separations and the untested high degrees near the diagonal. It makes no assumption about where the minimum coefficient occurs.",
    "compute": "Use exact RSK rows and batch by s=m+n. Choose a power of two B>2s!, and cache Q_i=P_i(B)P_{s−i}(B). In G+Q_{m−1}−Q_m, where G=(B/2)Σ_{d=0}^s B^d, digit d is exactly B/2+D_d: both product coefficients are bounded by s!, so no carry or borrow crosses digits. A cleared digit high bit therefore identifies a negative coefficient. Recompute any hit by direct hook-length convolution and report (m,n,d) and both exact product coefficients. If the budget expires, report the last fully checked n."
  }
}
