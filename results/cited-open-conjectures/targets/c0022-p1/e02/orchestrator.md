{
  "action": "deepen",
  "reason": "The first round mostly tested whether new constructions were distance-regular. A catalogue of realized intersection arrays lets us test the conjecture directly, without spending runs on that prerequisite.",
  "hypothesis": {
    "idea": "A known distance-regular graph has a late increase in \(1-u_i\) large enough for an interior score to beat both endpoints. Test realized arrays in increasing diameter, including primitive graphs rather than just antipodal covers.",
    "why": "The diameter-seven example shows that a final score drop is possible. The decisive statistic is not the drop itself but the smaller of the two margins against the endpoints.",
    "compute": "For each catalogued array of diameter d≥5, isolate θ₁ as the second-largest root of the intersection matrix characteristic polynomial and compute its cosines by the three-term recurrence. For each d/2<i≤d−2, determine the exact sign of D(i,e)=i²(1−u_e)−e²(1−u_i) for e=d−1 and e=d. Start at d=5, where only i=3 needs testing. Require both signs to be strictly positive and trace any hit to an explicit graph construction. If there is no hit, report the catalogue coverage and the realized graph closest to beating both endpoints."
  }
}
