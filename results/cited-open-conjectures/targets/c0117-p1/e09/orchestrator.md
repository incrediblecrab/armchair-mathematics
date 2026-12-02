{
  "action": "deepen",
  "reason": "The observed insertion threshold \(2m-3\) has a counting explanation. It could exclude an infinite region with all of \(m,n,d,r\) unbounded, rather than extending a fixed-degree certificate by one.",
  "hypothesis": {
    "idea": "For n≥2m−3 and d≥2m−2, every insertion contribution to D is nonnegative. Find the sharper degree frontier where this argument stops working, then search just below it.",
    "why": "Write A=p(m−1,k), B=p(m,k), C=p(m−1,k−1). The C permutations ending in the maximum are counted separately. In every other permutation counted by B, deleting the maximum or deleting the last entry preserves LIS length: no increasing subsequence can contain both. Each deletion class has size at most (m−1)A, and their overlap has size at least A: insert the maximum immediately before the earliest LIS end in each permutation counted by A. This gives B≤(2m−3)A+C, settling the endpoint u=1 uniformly.",
    "compute": "Verify the overlap injection and the other endpoint u=n−ℓ+1, where ℓ=d−k. For A>C and k≥2, ordinary insertion gives B≤(m−1)A+(m−k+1)C. The endpoint exceeds this bound by (ℓ−m+1)(A−C)+(n−2m+k+1)C, nonnegative in the proposed region; handle k=1 directly. Then, for each tested m, use the exact B at n=2m−3 to find the least degree above which all endpoints pass for every larger n. Test newly exposed cases below that frontier by exact convolution; only a negative D, not a failed endpoint, is a counterexample."
  }
}
