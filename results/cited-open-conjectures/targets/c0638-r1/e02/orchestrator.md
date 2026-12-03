{
  "action": "extremes",
  "reason": "The smallest relative gap occurs near the predicted weakest point, k/n = 2−√2. The key test is whether the exact LIS counts retain the marked-subsequence model’s positive curvature there, not merely whether the two counts have comparable size.",
  "hypothesis": {
    "idea": "For α=k/n in [0.55,0.65], the exact relative gap is (2/α + 1/(1−α))/n + O(n⁻²) uniformly. If so, the weakest gap in this band is asymptotic to (3+2√2)/n and approaches zero from above.",
    "why": "Set r=n−k and B=binom(n,r)²r!. Reindexing the logged exact formula by ℓ=r−j gives P/B as an alternating sum whose ℓth unsigned term is binom(2k+2ℓ−1,ℓ) times the falling factorial (r)↓ℓ divided by the squared rising factorial ((k+1)↑ℓ)². For fixed ℓ this tends to (2r/k)^ℓ/ℓ!, suggesting the smooth positive correction exp(−2r/k).",
    "compute": "Confirm the formula’s range, then use a summable factorial bound on the terms and their first two k-differences to test whether the centered second difference of log(P/B) is O(n⁻²) uniformly on the band. Independently scan the band with exact integers at n=200,400,800, recording the minimizing k and n times the relative gap. If any gap is negative, report n,k and the three exact adjacent counts as the certificate."
  }
}
