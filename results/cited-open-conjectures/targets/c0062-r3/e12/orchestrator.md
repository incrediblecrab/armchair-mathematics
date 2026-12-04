{
  "action": "team",
  "reason": "The exact results through size 14 favor positivity. Run the size-15 all-k certificate alongside two searches that reach larger partitions: one targets a specific unchecked coefficient, the other tests whether increasing a known source of cancellation can make the complete coefficient negative.",
  "hypothesis": {
    "idea": "Test three cases in parallel: strict dominance pairs at size 15; the offset U−2m for (4m,2m)→(3m,3m−1,1) at k=m; and (m,m,b)→(m−1,m−r,b,r,1) for r=3,4 and r≤b≤m−r.",
    "why": "The edge target has third part 1, so only the constant and linear terms in a third variable are needed. The last family extends the signed r=2 example while keeping the total number of boxes below the target’s third row fixed at r+1.",
    "compute": "Apply the established chamber certificate at size 15; a negative Newton difference is not a witness. For the edge family, invert the two-variable Hall–Littlewood expansion at z=0, subtract those same basis terms through order z, then divide the linear coefficient by xy and invert again to obtain the target coordinate. Extract A(m,U−2m) exactly. For the signed family, let f_j=[q^j]F/(1−t)^n and a be the first nonzero layer. Scan 0≤s<k using the complete coefficient [t^(k+s)]f_a+[t^s]f_(a+1) at d=(a+1)k+s. Recompute any negative result independently by integral branching and Hall–Littlewood inversion."
  }
}
