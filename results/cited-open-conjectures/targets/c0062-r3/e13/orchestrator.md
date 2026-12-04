{
  "action": "deepen",
  "reason": "The evidence favors positivity. The three existing ray numerators can settle every coefficient for those pairs at every k, including finite-k values and degrees between sampled rays. Their direct-check cutoffs are only 25, 28, and 31.",
  "hypothesis": {
    "idea": "Test the full coordinate for (m+3,m+1,m) → (m+1,m,m−1,4) at m=7,6,5, starting with size 25.",
    "why": "A positive leading term on a sampled ray does not rule out a negative coefficient at finite k or near a chamber boundary. The exact numerators already contain the data needed to test both.",
    "compute": "For each pair, divide F(t^k,t) exactly by (1−t)^n and inspect every coefficient for 1≤k≤L. For k>L, apply the size-14 Newton certificate to d=ik+s, checking fixed-s lines, mixed chambers, and the exterior d≥Qk separately. A negative Newton difference is not a witness: subdivide that chamber or locate an explicit (k,d) with A(k,d)<0. Independently recompute any such coefficient by integral branching and Hall–Littlewood inversion."
  }
}
