[
  {
    "idea": "Test the shoulders of a moving peak. For 121 ≤ n ≤ 254 and 2 ≤ 2√n − h ≤ 8, select pairs where P(n,h) ≥ P(n,h+1) but P(n+1,h) < P(n+1,h+1).",
    "why": "Appending one letter can raise the LIS by at most one. A reversal identifies two sizes where mass shifts between adjacent lengths. The local maximum itself cannot violate log-concavity, but the next outward ratio on either shoulder could.",
    "compute": "At both sizes test every center j from h−1 through h+2. Build one exact table for this and the next search: start with F₀=1 and F₁=Σ z^r/(r!)² through degree 560. Equation (2.47) gives F_{j+1}F_{j−1}=F_j(F′_j+zF″_j)−z(F′_j)². Iterate through j=48 using truncated series modulo word-size primes greater than 560. A CRT modulus product exceeding 512! uniquely recovers each cumulative count U(n,j)=(n!)²[z^n]F_j for n≤512; difference adjacent counts before testing.",
    "progress_signal": "Record the largest exact P(n,j−1)P(n,j+1)/P(n,j)² at a shoulder. A value above 1 certifies failure: report the size, center, three integer masses and negative gap. An ordering reversal alone is not a violation."
  },
  {
    "idea": "Test the left-side crossover where passing from cumulative counts to individual masses could reverse the curvature: 256 ≤ n ≤ 512 and n^(1/4) ≤ 2√n − k ≤ 3n^(1/4).",
    "why": "On this scale the saddle quantity (2√n−k)²/k is of order one. The preceding cumulative count need not be negligible. Writing b_j=1−U(n,j−1)/U(n,j) exposes the exact factor that could undo log-concavity of U.",
    "compute": "Sweep every consecutive n and k in the strip using the same table. At fixed n compute the rational factors R_U=U_k²/(U_{k−1}U_{k+1}) and R_b=b_k²/(b_{k−1}b_{k+1}). Mark the cases with 1/3 ≤ U_{k−1}/U_k ≤ 2/3, but test the entire strip.",
    "progress_signal": "R_U ≥ 1 and R_b < 1/R_U identifies the proposed mechanism; their product is exactly the mass ratio, not an asymptotic estimate. Report the integer triple and gap for any product below 1. Otherwise the minimum product gives an exact margin for the strip."
  },
  {
    "idea": "Test whether mixing shapes with tied versus uniquely longest rows creates a dip. Use 51 ≤ n ≤ 72 and 3√n/4 ≤ k ≤ 5√n/4.",
    "why": "At first-row length j, split the actual RSK mass into A_j from shapes with λ₂=j and B_j from shapes with λ₂<j. Even if both classes are log-concave separately, their sum need not be when their proportions change across neighboring widths.",
    "compute": "Generate partitions through size 72 with first row at most 11, enough for every tested neighbor. Starting with f(empty)=1, sum f over removable-corner predecessors to obtain each tableau count. Add its square to exactly one bin, A_j or B_j. Compute D from P_j=A_j+B_j and retain the mixed term X=2A_kB_k−A_{k−1}B_{k+1}−B_{k−1}A_{k+1}.",
    "progress_signal": "Compare −X with the sum of the two within-class gaps. If it exceeds that sum, the three bin totals give an exact negative-gap certificate. A negative X alone measures erosion of the margin, not failure of Chen’s inequality."
  }
]
