{
  "action": "team",
  "reason": "Start with three complementary tests: look for a finite failure, extend the exact search beyond partition enumeration, and locate the regime where the inequality is closest to equality.",
  "hypothesis": {
    "idea": "A sign change may occur in a narrow range of k that moves with n. Track the smallest relative margin in each row rather than testing only the mode or a fixed tail.",
    "why": "For interior k, the sign of M(n,k) = P[n,k]^2/(P[n,k-1]P[n,k+1]) - 1 is exactly the sign required by Chen. Comparing these rational margins across k identifies near failures without bias from the sizes of the counts.",
    "compute": "1. Enumerate partitions λ of n and sum (n!/product of hook lengths of λ)^2 by first row λ₁=k, using RSK. Scan all interior k and report the first negative integer difference, if any. 2. Independently extend the scan using Gessel's formula: for A[n,k] counting LIS ≤ k, extract A[n,k]=(n!)²[x^(2n)]det(I_{i-j}(2x))_{i,j=1}^k, then difference adjacent cumulative counts. Cross-check overlapping rows. 3. Track the minimizing k and exact M in each computed row; use its observed scaling to target larger n. For any negative margin, return n, k, all three exact counts, and their signed integer difference."
  }
}
