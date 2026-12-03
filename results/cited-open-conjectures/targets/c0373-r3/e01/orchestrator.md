{
  "action": "team",
  "reason": "There are no prior computations. Test three possible failure regimes: a small row, the widening peak at larger n, and a tail entry whose neighbors grow at different rates under L.",
  "hypothesis": {
    "idea": "A row may survive several iterations before its first negative entry appears. Search by iteration depth as well as by n.",
    "why": "There is an exact stopping rule for each row: if every entry of a positive iterate satisfies 2a_k² ≥ (3+√5)a_{k-1}a_{k+1}, all later iterates are nonnegative. This distinguishes certified rows from rows that merely pass a depth cutoff.",
    "compute": "1. Enumerate partitions λ of n through at least n=50; by RSK and the hook-length formula, sum (f^λ)² by λ₁ to obtain exact rows. With zero boundaries, iterate L until a negative entry or the stopping rule. 2. Extend the peak search to larger n using Gessel's formula F(n,k)=(n!)²[z^{2n}]det(I_{i-j}(2z))_{i,j=1}^k for the count with LIS ≤ k; difference adjacent counts before iterating. 3. Search deeper in both tails at larger n using local windows: L^j(a)_k needs only the original entries k−j through k+j. For any hit, report n,k,j and the three exact entries of L^{j−1} whose square-minus-product is negative."
  }
}
