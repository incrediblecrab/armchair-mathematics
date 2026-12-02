{
  "action": "deepen",
  "reason": "Test p=41, the first unresolved prime. For two planar sections, the exact number of mixed directions at each height ratio can be computed before choosing their spatial placement. This can rule out cores that pass all fiber-size bounds.",
  "hypothesis": {
    "idea": "No common-axis core tuple at p=41 fits the 40-direction nonaxial budget once exact mixed-direction counts are imposed.",
    "why": "Let F_i(a) be the axial coordinates at nonzero height a in section i. At ratio t, the mixed directions from sections i,j have exactly c_ij(t)=|⋃_a (F_j(ta)−F_i(a))/a| distinct axial slopes. Independent shears x↦x+β_i a translate this entire union by tβ_j−β_i, preserving its size.",
    "compute": "Run the layer and common-axis capacity screens for 3≤k≤10, retaining actual cores for surviving budgets and all relative axis stabilizers. For quotient vectors w_i on distinct rays, charge c_ij(t) to span(tw_j−w_i). Reject if a charge exceeds an occupied ray's budget, or if the sum of maximum charges on external rays exceeds E. Check the accounting against the known 39-direction example at p=37. For survivors, enumerate shears and certify any violation directly from 41 distinct points, a nonzero frame determinant, and the full normalized difference set."
  }
}
