{
  "action": "deepen",
  "reason": "Height 12 is the first unresolved Vámos case. Lower-height searches found hundreds of thousands of assignments with the wrong Euler sign and positive volume that failed nefness. Enforcing the full point-interval constraints before testing the sign targets that bottleneck directly.",
  "hypothesis": {
    "idea": "Test whether Vámos admits a counterexample at a=12. Split by the orbit and height of a tallest plane T, with 4≤c_T≤11, and require both a line of height at least two and positive line or triple height inside X.",
    "why": "Every Vámos line is a pair. On [p,E], subtract the mandatory weight b_{pq} at each q≠p. The remaining nonnegative weights have total 12−Σ_q b_{pq} and must simultaneously cover demand c_H−Σ_{q∈H−p}b_{pq} on every H−p. This is an exact seven-variable rational feasibility test, stronger than checking disjoint plane demands separately.",
    "compute": "Encode these weight constraints and the other flat intervals directly in exact mixed integer/rational linear arithmetic. Use selectors for each possible line and plane height. Since 0≤δ_L≤12−b_L, gating δ_L by the selected line height makes both V≥1 and P≤−1 exact linear constraints after tabulating powers and binomials. For any hit, export all heights and rational interval witnesses, then independently recompute V by Chow reduction and P in the K-ring. Count only exactly infeasible shards toward an exclusion."
  }
}
