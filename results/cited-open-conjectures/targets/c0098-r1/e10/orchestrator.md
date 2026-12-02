{
  "action": "deepen",
  "reason": "The 4,001 remaining budgets at p=37 passed separate height-threshold tests, but all thresholds and all section pairs must fit the same external-direction budget. Test that joint constraint before enumerating ray placements. The twelve k=6 budgets are the smallest batch.",
  "hypothesis": {
    "idea": "Count external directions in layers. Let e_h be the number of external quotient rays carrying at least h spatial directions. Then E=Σ_h e_h exactly, and e_h is nonincreasing.",
    "why": "Let u_i(s) count heights in section i whose fiber has at least s points. For positive u_i(s),u_j(t), Kneser forces at least K=min_{q|36} q(ceil(u_i(s)/q)+ceil(u_j(t)/q)−1) distinct height ratios. Each gives a distinct quotient ray carrying at least s+t−1 directions by Cauchy–Davenport. For h≤s+t−1, at most #{ℓ≠i,j : d_ℓ≥h} of those rays can be internal. Thus every pair gives a lower bound on the same e_h; summing the layer bounds does not double-count directions.",
    "compute": "For each surviving profile, maximize max(0,K−#{ℓ≠i,j : d_ℓ≥h}) over eligible pairs and thresholds for each h, take suffix maxima, and reject if their sum exceeds 36−Σd_i. Report survivors by k. For survivors, starting at k=6, require one affine orbit of the same axis set A to realize every section's fiber profile within its slope budget. Record the first failed constraint for each exclusion; certify any actual lift by its 37 distinct points, a nonzero frame determinant mod 37, and the full normalized direction set."
  }
}
