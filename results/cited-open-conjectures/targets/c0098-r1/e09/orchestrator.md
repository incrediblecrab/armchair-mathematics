{
  "action": "deepen",
  "reason": "At p=37, test a constraint the section-capacity screen does not use: two parallel fibers of sizes s and t force at least s+t−1 directions, and different height ratios force those directions into disjoint classes. This can prune budgets before enumerating planar cores.",
  "hypothesis": {
    "idea": "The height multiplicities of the sections may already be incompatible with the external-direction budget E, even when each section separately fits its local budget.",
    "why": "Project along the richest line. Let h_i(s) count the nonzero heights in section i whose fiber contains at least s points. For sections i,j, a height ratio determines a unique quotient direction. Cauchy–Davenport gives at least min(p,s+t−1) spatial directions above that quotient direction. For positive x=h_i(s), y=h_j(t), Kneser's theorem gives at least K(x,y)=min_{q|(p−1)} q(ceil(x/q)+ceil(y/q)−1) distinct ratios.",
    "compute": "At p=37, k=3,…,8, enumerate nonincreasing integer profiles with sum_s h_i(s)=n_i and h_i(s)=0 for s>min(k,d_i−k+1). At each level m=1,…,2k−1, take the maximum of 0 and K(h_i(s),h_j(t))−#{l≠i,j : d_l≥m} over pairs i<j and positive profile entries with s+t−1≥m. Sum these maxima over m: the result is a lower bound on E, so reject if it exceeds p−1−sum_i d_i. Report survivor counts by (k,r). For r=3 survivors, normalize the quotient ray vectors to v₁+v₂+v₃=0 and test actual height sets: a mixed pair projects along the third ray exactly when its heights are negatives, so the three pairs cannot choose their internal ratios independently."
  }
}
