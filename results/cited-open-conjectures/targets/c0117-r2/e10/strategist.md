[
  {
    "idea": "Test the end of the equal-width plateau at even degree d=2k, with k=18,19,20 and gaps of order m/k rather than fixed small gaps.",
    "why": "Far below the typical LIS width, the (k,k) split has the same exponential growth factor in A and B. The competing (k−1,k+1) split gains relative weight on the scale (1−1/k²)^(2m)(1+1/k)^(2g), predicting a changeover near g=m/k. The hypothesis is that the full margin dips during that changeover, not that either split alone is negative.",
    "compute": "For m in {8k²,10k²,11k²}, scan every integer g from 0 through floor(2m/k), with n=m+g. Compute A and B by exact convolution and locate the first g where p(m,k−1)p(n,k+1) exceeds p(m,k)p(n,k). The largest required row is 4841 and the largest width is 39, both within the reported cache.",
    "progress_signal": "Report (m,n,d,A,B) if A<B. Otherwise report the exact minimum of D/B on each side of the observed changeover, distinguishing an interior dip from a minimum at g=0."
  },
  {
    "idea": "Look for a strong-only failure: a first bad gap after positive diagonal and smaller-gap tests, anywhere in the complete slab 129≤n≤255.",
    "why": "Write Δ(m,n)=P_{m−1}P_{n+1}−P_mP_n. The identity P_nΔ(m,n+1)=P_{n+1}Δ(m,n)+P_{m−1}Δ(n+1,n+1) explains why positive earlier tests do not settle the next gap: division by P_n need not preserve coefficientwise positivity. An isolated negative degree could therefore escape searches centered on small diagonal margins.",
    "compute": "Reconstruct every row through s=256: the cached Gessel columns give k≤127, and every k≥128 satisfies s≥2(s−k), so the stable deficit formula gives the rest. Scan all outstanding pairs in increasing gap. For speed, pack products in a power-of-two base Q>2(256!)² and add a Q/2 guard to each degree before subtracting; a cleared guard identifies a negative coefficient without confusing it with a borrow.",
    "progress_signal": "Decode both unsigned coefficients at the first cleared guard to give the exact witness. If no guard clears, the all-degree certificate advances from n≤128 to n≤255 without assuming any insertion ordering."
  },
  {
    "idea": "Test whether lower-order hook corrections reverse the full coefficient on the stable rays m=8t, n=9t, d=17t−r, for r=160 and 176.",
    "why": "These rays have a growing gap and no hook-stability crossing. The leading homogeneous part of B is (m²+n²)^r/r!, which favors transferring one unit to the longer side. The plausible failure is at finite t, where the lower-order terms matter and the leading deficit allocations on both sides exceed 62.",
    "compute": "Start at t₀=ceil((2r+1)/8), so every split is stable. Evaluate D(t)=Σ_{a=0}^r [b_a(8t−1)b_{r−a}(9t+1)−b_a(8t)b_{r−a}(9t)] at 2r consecutive integers starting at t₀. This determines D exactly: each product has degree at most 2r and the shift cancels its top degree. Form the forward differences at t₀.",
    "progress_signal": "A negative integer value gives a witness; a negative forward difference alone does not. Nonnegative forward differences certify the entire infinite ray. That outcome would strengthen the current evidence favoring the conjecture."
  }
]
