{
  "action": "deepen",
  "reason": "The smallest unresolved row is n=61, and the weakest tested margin at n=144 was at the right edge of the peak window. A whole-row search tests the missing shoulder without guessing where a failure occurs.",
  "hypothesis": {
    "idea": "A right-shoulder entry outside the tested window may turn negative before its row reaches the invariant log-concavity threshold.",
    "why": "Neither the peak-window computation nor the fixed-defect tail certificate covers the full shoulder. Both stop at order four there or earlier.",
    "compute": "Search complete rows n=61 through 144 in increasing order. For N=144, start with D_0=1 and D_1=sum_j x^j/(j!)^2 through degree 2N. Use the Toda recurrence D_{k+1}D_{k-1}=D_k(D_k'+xD_k'')-x(D_k')^2, allowing one degree of precision loss per step. Recover P_{n,k}=(n!)^2[x^n](D_k-D_{k-1}) exactly, using CRT with primes above 2N and product above N! if needed. Check each row sums to n!. Apply L with zero boundaries until an entry is negative or the entire nonnegative row satisfies a_k^2 >= ((3+sqrt(5))/2)a_{k-1}a_{k+1}, tested by exact integer comparisons. For a failure, report n, k, the first failing order, and the exact preceding triple certifying the negative entry; otherwise record the certification depth for each row."
  }
}
