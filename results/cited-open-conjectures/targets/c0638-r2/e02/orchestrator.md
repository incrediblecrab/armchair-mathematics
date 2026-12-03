{
  "action": "extremes",
  "reason": "The smallest observed ratio is in the right tail. The marked-subsequence count predicts the weakest curvature near k=(2−√2)n, but does not bound the true ratio. An exact right-half sweep can test that prediction without assuming where the minimum lies.",
  "hypothesis": {
    "idea": "The minimum right-half ratio approaches 1 from above near k=(2−√2)n. Look for a sign reversal or a competing minimum elsewhere in that half.",
    "why": "For n≤2j+1, the exact mass is P(n,j)=Σ_{t=j}^n (−1)^(t−j) binom(n,t)^2 (n−t)! binom(2t−1,t−j). This is the de-Poissonized Plancherel count for j to occur among the shifted row lengths λ_i−i+1. A lower row attaining j would force λ₁≥λ₂≥j+1 and hence n≥2j+2. Thus for k>n/2 the formula is exact for all three masses, not just a tail approximation.",
    "compute": "Cross-check the sum against the existing exact masses in their overlap. Sweep every n/2<k<n at n=256,512,1024,2048, and test the five centers nearest (2−√2)n for every 257≤n≤512. Compare integer minors and locate each swept row's minimum ratio by cross-multiplication. Independently recompute any negative triple by the RSK cumulative determinant and report its three masses and exact signed minor."
  }
}
