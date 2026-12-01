{
  "action": "extremes",
  "reason": "The closest known approach to a multiple root occurs for PG(6,q) ⊕ U₂,ₙ near n=q²+1. Instead of extending that direct-sum search, perturb the interaction between the summands and test whether the close pair leaves the real axis.",
  "hypothesis": {
    "idea": "Choose points a and b in the respective summands and add k new points freely on the line through a and b. This gives an explicit rank-nine matroid: represent the summands in complementary spaces over F_q(t), take U₂,ₙ on a line containing b, and use the new columns a+tⁱb for 1≤i≤k. At k=0 this recovers the benchmark.",
    "why": "The mixed line changes flags without changing the rank or either summand restriction. The search has two tunable parameters but low algebraic cost: a chain of flats can distinguish at most one point of U₂,ₙ other than b before it contains that whole line, and at most one new point before it contains the mixed line. Thus for n≥3 and k≥2 the flag counts, and hence the gamma coefficients, are separately affine in n and k.",
    "compute": "For a subset with old parts X,Y and c new points, its rank is rk(X)+rk(Y)+min(c, 1[a∉span(X)]+1[b∉span(Y)]). Use this to group flats by subspace dimension and incidence with the marked points, then apply the exact flat recurrence. Treat k=0,1 separately; for k≥2 recover the bilinear gamma quartic from four evaluations per q. Start at n=q²+1 and vary n on both sides, using the quartic discriminant to locate collisions and exact Sturm counts to test integer parameters. Confirm any failure by recomputing H* directly at the stated (q,n,k), not by interpolation alone."
  }
}
