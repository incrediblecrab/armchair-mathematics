{
  "action": "deepen",
  "reason": "Test whether inserting the largest entry gives a coefficientwise proof. The same computation checks the original conjecture in every degree, filling the even-total and intermediate-degree gaps.",
  "hypothesis": {
    "idea": "Let B_s(x) count permutations of size s with a marked insertion slot where inserting s+1 raises the LIS, weighted by x to the original LIS length. For s=m-1<t=n, set W=P_s B_t-B_s P_t. Test the stronger bound 0 ≤_x W ≤_x (t-s)P_s P_t.",
    "why": "Every insertion either preserves the LIS or raises it by one, so P_{s+1}=(s+1)P_s+(x-1)B_s. Thus the required difference is exactly ((t-s)P_s P_t-W)+xW. The proposed bounds make both terms coefficientwise nonnegative without relying on cancellation.",
    "compute": "From exact Gessel counts U_{s,k}=#{LIS≤k}, compute [x^k]B_s=(s+1)U_{s,k}-U_{s+1,k}: the missing insertions are exactly those crossing from k to k+1. Check both bounds and the original difference in all degrees for 1≤s<t≤200, starting with even totals. If a bound fails at degree j, inspect the original difference at j and j+1; a failed bound alone is not a counterexample. Verify any negative original coefficient independently by RSK hook-length sums at its explicit (m,n,d)."
  }
}
