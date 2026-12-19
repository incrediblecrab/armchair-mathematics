{
  "action": "extremes",
  "reason": "Reciprocity pairs degrees k and D−k, where D=125n²−25n+4. An exact lower-half scan therefore tests every coefficient for small n. For larger n, the first useful moving boundary is k=5n+1, where the coefficients stop following the unrestricted partition formula.",
  "hypothesis": {
    "idea": "Look for the smallest extra negative coefficient, first across complete small cases and then near the moving product cutoffs for larger n.",
    "why": "For k≤5n the product gives [q^k]P_n=p(k)−2p(k−1)+p(k−2), with p(j)=0 for j<0. At k=5n+1 the part-size restriction first matters; by k=30n the scan also crosses both denominator shifts and every numerator exponent.",
    "compute": "For 1≤n≤20 scan through floor(D/2); for 21≤n≤150 scan through 30n. Use exact integer arrays truncated at the scan bound: start with (1−q)², divide by each 1−q^j for j=1,…,5n,10n−1,15n−1 by ascending addition, and multiply by each 1−q^j for j=25n+1,…,30n by descending subtraction. Check that the coefficient at 1 is −1 and every other scanned coefficient is nonnegative. Return the first violation with its exact (n,k,coefficient), or report the bounds exhausted."
  }
}
