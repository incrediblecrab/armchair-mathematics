{
  "action": "team",
  "reason": "Start with an exact search, while independently testing whether the central peak or a tail is the better place to extend it.",
  "hypothesis": {
    "idea": "Test three possibilities in parallel: a modest n fails after repeated applications of L; a failure emerges near k = 2√n on the n^(1/6) scale; or a failure occurs in a tail outside that window.",
    "why": "The finite search can settle individual rows. For larger n, the peak and tails have different shapes, so analyzing them separately can identify specific (n,k,j) to test rather than just increasing the search bound.",
    "compute": "1. Compute exact rows by RSK: sum (f^λ)^2 over partitions λ of n with λ₁=k, using the hook-length formula. Check each row sums to n!, then iterate L with zero boundary values. A nonnegative iterate satisfying a_k² ≥ ((3+√5)/2)a_{k-1}a_{k+1} throughout certifies that row forever. 2. In the central window, iterate the continuum analogue g ↦ (g′)²−g g″ on the Tracy–Widom GUE density to locate candidate negative regions. 3. Scan the tails for the smallest curvature ratios across iterates. Treat these last two searches only as guides: certify any failure by giving n,k,j and the exact three adjacent entries of L^(j−1) whose update is negative."
  }
}
