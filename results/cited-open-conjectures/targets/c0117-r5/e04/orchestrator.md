{
  "action": "deepen",
  "reason": "The reported checks leave most off-diagonal coefficients unexamined even though the exact rows through 129 are available. An exhaustive scan can close that gap without assuming the worst degree is near a mode or an edge.",
  "hypothesis": {
    "idea": "A negative coefficient may occur at an intermediate degree for unequal indices, outside the sampled windows.",
    "why": "Individual width splits can be negative, but only their full sum is a certificate. Testing every degree avoids using a split or a normalized margin as a proxy.",
    "compute": "Scan every degree for 3 ≤ m ≤ n ≤ 128, starting with n ≤ 45. Pack each row as P_s(B), where B is a power of two greater than 2(129!)². For each pair, decode P_{m−1}(B)P_{n+1}(B)−P_m(B)P_n(B) in balanced base B; the factorial bound makes every decoded digit the exact signed coefficient. Verify any negative digit independently by the two RSK hook-length convolutions and report (m,n,d) and both integer totals. If none is negative, report the certified range and any interior zeros, then extend the same scan through n=192."
  }
}
