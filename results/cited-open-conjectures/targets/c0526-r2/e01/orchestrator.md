{
  "action": "extremes",
  "reason": "Each FFK inequality has an exact integer test. Scanning every adjacent pair in increasing fence size can identify the smallest counterexample without assuming which face dimension is most restrictive.",
  "hypothesis": {
    "idea": "For some D and j, γ[D,j+1] exceeds the maximum number of (j+1)-element faces permitted by γ[D,j] j-element faces in a balanced complex.",
    "why": "One strict excess certifies failure. If none occurs, the pairs closest to the bound give a concrete regime for asymptotic analysis.",
    "compute": "Scan D=2 through 200. Put s=floor((D-2)/2). For M=1 through s+1, compute Ω_D(M) by counting words by last letter, alternating inclusive prefix and suffix sums. Recover h through degree s using (1.1), then recover γ by triangular subtraction in (3.8). Set r to the largest nonzero γ index. For every 1≤j<r, use the canonical r-colored binomial expansion of γ[D,j] to compute its exact FFK upper bound U on γ[D,j+1]. At the first violation, retain D, j, the γ-vector, the colored expansion, and the strict inequality. If all pass, report the tested range and the smallest relative slack (U−γ[D,j+1])/U, not a proof for all D."
  }
}
