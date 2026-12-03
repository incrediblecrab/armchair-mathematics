{
  "action": "extremes",
  "reason": "Reciprocity pairs k with D-k, where D=125n²-25n+4. Also, for k≤5n the coefficient is independent of n. These facts let us search small n exhaustively and test the moving edge at larger n without duplicating work.",
  "hypothesis": {
    "idea": "Look for the smallest failing n first, then test for a thin band of negative coefficients at k=O(n) that appears only at larger n.",
    "why": "The finite denominator cutoff first changes the stable edge coefficient at k=5n+1. The two extra denominator factors first contribute at 10n-1 and 15n-1, and numerator subtraction begins at 25n+1. Exact scans across these transitions are more informative than sampling isolated degrees.",
    "compute": "For n=1 through 24, scan every k≤floor(D/2); for n=25 through 200, scan through k=30n. Expand the defining product with exact integer arrays truncated at the scan limit: multiply by each 1-q^r by descending shifted subtraction and divide by each 1-q^r by ascending shifted addition. Flag either a negative coefficient outside k=1 or a coefficient other than -1 at k=1. Independently recompute any hit using the Gaussian-binomial recurrence before reporting it."
  }
}
