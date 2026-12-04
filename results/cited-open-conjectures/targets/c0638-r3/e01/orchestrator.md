{
  "action": "extremes",
  "reason": "Search complete rows first to locate the smallest failure or, if none appears, identify where the exact inequality comes closest to equality.",
  "hypothesis": {
    "idea": "The smallest interior ratio may occur in the right tail near k = (2 − √2)n rather than near the typical LIS length.",
    "why": "The expected number of increasing subsequences of length k is A_k = binom(n,k)/k!. Its adjacent log-concavity ratio is exactly (1+1/k)^2(1+1/(n−k)), whose leading excess over 1 is minimized near that k. This is a search heuristic, not a certificate for P.",
    "compute": "For n = 1 through 60, use RSK and the hook-length formula to sum (n!/∏h(c))² over partitions λ of n grouped by k = λ₁. Check each row sums to n!, then test every adjacent triple with integer arithmetic. Report the first negative difference with its three counts; otherwise locate each row’s smallest interior ratio by exact cross-multiplication and compare its k with the prediction."
  }
}
