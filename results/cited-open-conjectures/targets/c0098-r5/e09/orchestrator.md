{
  "action": "deepen",
  "reason": "Tight rays eliminated 377 of the 395 assignments at p=31. The plane-plus-exterior bound gives p≥2(m+b) for a ray with axis size m and largest off-axis fiber b, so the interval argument behind those exclusions can be made independent of the prime.",
  "hypothesis": {
    "idea": "If a ray costs exactly m+b−1 non-axis directions and b≥2, no third fiber is possible unless b=m. In that case the only possible addition is one point halfway between the two fibers. Charge every profile violating this rule at least one extra direction before assigning caps.",
    "why": "Vosper normalizes the two height sets to [0,m−1] and [0,b−1], with slope interval C=[1−m,b−1]. A point at t≠0,1 forces progressions of lengths m and b in C with steps u=1/t and v=1/(t−1). Since p≥2(m+b), consecutive differences have unique signed representatives in [−(m+b−2),m+b−2]. Thus (m−1)|u| and (b−1)|v| are both at most m+b−2, while v−u=uv modulo p. These constraints leave only b=m, t=1/2, with normalized height (m−1)/2.",
    "compute": "Verify the classification, including the b=1 boundary: after marking (1,0), every additional singleton (t,h) must satisfy h+tA=A, and its chord to (1,0) must have slope in −A. Regenerate the p=31 control, then run the strengthened sieve at p=37 and test positive-slack survivors by exact chord enumeration. Count a survivor as a counterexample only after exhibiting all 37 points, a nonzero affine-frame determinant, and at most 37 normalized directions."
  }
}
