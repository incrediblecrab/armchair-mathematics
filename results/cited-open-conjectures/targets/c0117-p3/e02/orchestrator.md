{
  "action": "deepen",
  "reason": "The nearest observed equality is already explained by the top-degree formula. The main gap is the diagonal and near-diagonal interior: beyond n=44, no odd diagonal degree was tested, and the even-degree search stopped at d=24.",
  "hypothesis": {
    "idea": "Search for a negative full coefficient at m=n or just below it, with both d and m+n−d growing. Compute full LIS rows so the search does not presuppose which degree is most vulnerable.",
    "why": "The diagonal already exhibits negative balanced summands. The relevant test is whether the other splits still compensate outside the bounded-width grid; the unequal-index results also single out the nearest tested indices as giving the closest ratios.",
    "compute": "Target 45≤n≤300, 0≤n−m≤8, and every interior degree. Generate exact rows using F_k(z)=Σ_t #{π∈S_t:LIS(π)≤k}z^t/(t!)². Starting with F_0=1 and F_1=Σ_t z^t/(t!)², use the Toda identity F_{k+1}F_{k−1}=F_k(F_k′+zF_k″)−z(F_k′)², budgeting one extra series term per width step. Difference adjacent widths, multiply by (t!)², and cross-check against the known rows through 45. Convolve all splits exactly. For any negative coefficient, report (m,n,d) and both integer product coefficients, independently recomputed from Gessel determinants. Otherwise report the completed range and the closest interior ratio outside the previously tested degree bands."
  }
}
