{
  "action": "deepen",
  "reason": "The endpoint test uses the worst terminal rank of a single permutation, but the coefficient only depends on its average. Averaging over RSK shapes can exclude an infinite region for widely separated indices and identify which remaining coefficients to compute exactly.",
  "hypothesis": {
    "idea": "For n≥4m, a negative contribution from an interior split j+k=d requires both k²<4m and T<S. This would replace the linear cutoff k≤2m−4 by a square-root cutoff throughout that region.",
    "why": "Conditional on shape λ of width k, the mean number L of appended ranks that increase the LIS is f^(λ+□₁)/f^λ=(n+1)∏ᵢ hᵢ/(hᵢ+1), with hᵢ the first-row hook lengths. Concavity of log(h/(h+1)) bounds this product between the hook-shape value and the value at equal fractional column heights: n/k≤L≤n(n+1)/(n+k²). Thus the mean preserving count e=n+1−L is at least (n+1)k²/(n+k²), which exceeds 2m−3 when n,k²≥4m. If S>T this suffices by C−T≤(2m−3)S; if T≥S, then eS+(L−1)T≥nS already suffices.",
    "compute": "Verify the shape-average identity by tableau branching and the two bounds by majorization. Starting at m=24, use e≥(n+1)k²/(n+k²) when S>T and e≤n+1−n/k when S≤T in e(S−T)+(n+1)T−C. Clear denominators to get exact candidate intervals in n for each split, then remove settled degrees and deficits. Search the surviving intervals using the full RSK or Gessel convolution; report a counterexample only with its exact negative coefficient."
  }
}
