{
  "action": "extremes",
  "reason": "The finite checks favor the identity. Sending one boundary label to infinity gives a different test: at rank six, a single finite polynomial comparison can check every degree in the stabilized regime, and any discrepancy lifts to an explicit finite level.",
  "hypothesis": {
    "idea": "Take n=6 and (k₀,…,k₆)=(K,0,1,0,2,0,1), so k=K+4. Test whether the arrays constrained by paths starting at (1,0) account for exactly the factors that survive on the product side as K grows.",
    "why": "Through degree d≤K, a path missing (1,0) has boundary load at most 4 and positive-frequency sum at most d, so it cannot violate the bound. A path through (1,0) has residual budget 4 and reaches precisely the positive vertices V={(c,i): 1≤c≤11, 1≤i≤c−1, i+c odd}. All other positive frequencies are free.",
    "compute": "Compute the weight polynomial H(q) of assignments on V by row transfer, enforcing the residual path bound with the other boundary entries retained. After dividing out the unrestricted array series, compare H(q)∏_{(c,i)∈V}(1−q^i) with ∏_{i<j}(1−q^{λ_i−λ_j−i+j})(1−q^{λ_i+λ_j+13−i−j}), where λ=(4,4,3,3,1,1). This comparison is exhaustive: every frequency in V is at most 4, ∑_V i=125, so the left polynomial has degree at most 625; the right has degree 229. If the first difference is at d, set K=d and report both original coefficients at d. The omitted modulus-dependent factors start above d."
  }
}
