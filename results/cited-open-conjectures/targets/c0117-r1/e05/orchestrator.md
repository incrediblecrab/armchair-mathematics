{
  "action": "deepen",
  "reason": "Maximum insertion can exclude a new infinite range: degrees d ≥ 3m−3, regardless of n. A sharper version can also exclude every degree once n is large relative to m, focusing the exact search on the remaining cases.",
  "hypothesis": {
    "idea": "Group the difference by each length-n permutation β of LIS length ℓ. If a and b count insertion slots for the new maximum that preserve or increase its LIS, β contributes x^ℓ((a+bx)P_{m−1}−P_m). Here a+b=n+1, a≥ℓ, and b≥1.",
    "why": "The bound P_m ≤ (2m−2+x)P_{m−1} holds coefficientwise for m≥2. A maximum at the end contributes xP_{m−1}. Otherwise, if deleting the maximum preserves the LIS, encode by deleting it and recording its position; there are at most m−1 positions. If deletion lowers the LIS, a longest subsequence ends at the maximum, so deleting the last entry instead preserves the LIS; its rank has at most m−1 choices. Thus β contributes nonnegatively whenever ℓ≥2m−2. At degree d≥3m−3 this covers every split k=d−ℓ≤m−1; at k=m the coefficient is b−1≥0.",
    "compute": "Sharpen the bound for each split using p_k=P_{m−1,k}, zero outside its support. Since ℓ≤a≤n, the minimum of a p_k+(n+1−a)p_{k−1} occurs at a=ℓ or a=n. Compare both endpoints with P_{m,k}; if every split passes, discard that triple rigorously. Compute the resulting all-degree cutoffs in n for small m, then scan the uncertified triples for 129≤n≤256 by exact convolution. A failed endpoint bound is not a counterexample; report one only if the full coefficient is a negative integer."
  }
}
