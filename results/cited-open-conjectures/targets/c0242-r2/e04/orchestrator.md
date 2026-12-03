{
  "action": "deepen",
  "reason": "Search unrestricted profiles at odd sizes. Reflection splits the four equations into two smaller exact lattice searches without assuming the profile is symmetric, sparse, or periodic.",
  "hypothesis": {
    "idea": "A counterexample may be assembled from two ternary vectors with complementary supports. This characterization is exhaustive at each odd n searched.",
    "why": "Write n=2h−1 and g=2F−1. For 0≤k<h set a_k=(g(k)+g(n−k))/2, b_k=(g(k)−g(n−k))/2, c_k=(−1)^k C(n,k), and r_k=n−2k. Exactly one of a_k,b_k is ±1 and the other is zero. Pairing reflected terms makes the four centered moment equations precisely Σ c_k r_k^j b_k=0 for j=0,2 and Σ c_k r_k^j a_k=0 for j=1,3. Conversely, any two such ternary solutions with complementary supports reconstruct a Boolean profile.",
    "compute": "Cross-check against brute force at n=15, then try n=119,125,143. For each two-row matrix compute a saturated integer kernel, reduce its basis, and enumerate lattice vectors of squared norm ≤h with rigorous bounds. This includes every ternary solution. Retain ternary vectors, including zero, and match complementary support masks. For each nonconstant match reconstruct g(k)=a_k+b_k, g(n−k)=a_k−b_k; output the support of F and its four exact integer moments, with the largest nonzero forward-difference order giving the exact degree. Count a size as excluded only if both enumerations and the match finish."
  }
}
