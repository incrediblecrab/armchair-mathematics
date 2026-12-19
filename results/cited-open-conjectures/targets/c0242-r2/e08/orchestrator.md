{
  "action": "extremes",
  "reason": "Five selected weights are the minimum possible: on at most four distinct weights, the four moment rows have full column rank. The five-jump search did not settle five-point supports, which require a different parity pattern. One exact search can cover both without a central-band cutoff.",
  "hypothesis": {
    "idea": "Look for a deficit-four profile with exactly five selected weights or exactly five jumps, allowing asymmetric placements beyond n=8192.",
    "why": "Write N=n for weights and N=n−1 for jumps. For nodes b₀<⋯<b₄, the Vandermonde null vector forces Dᵢ=C(N,bᵢ)∏_{h≠i}|bᵢ−bₕ| to be constant. Cancelling the shared gap in Dᵢ=Dⱼ shows that the reduced numerator and denominator of C(N,bᵢ)/C(N,bⱼ) are each at most N³. This gives an exact pair filter before any triple enumeration. Consecutive gaps must be odd for weights and even for jumps.",
    "compute": "Process prime-admissible n from 8193 through 10000 in order. Build the compatible-pair graph on the folded half-row: for fixed a, scan b>a until C(N,b)/C(N,a)>N³ by monotonicity; a failed reduced-denominator test alone is not a stopping condition. Lift edges by reflection, including equal-binomial mirror pairs. For each parity-compatible triangle b₀<b₁<b₂, interpolate the quadratic taking values 1/[C(N,bᵢ)∏_{h≤2,h≠i}|bᵢ−bₕ|] at its three nodes. Its roots are the only possible b₃,b₄. Require distinct integral roots in (b₂,N], the correct parity, and equality of all five Dᵢ. Reconstruct each survivor and certify it with the four exact forward differences of its Boolean profile. Report the last fully exhausted size for each family."
  }
}
