{
  "action": "deepen",
  "reason": "The evidence favors the conjecture, but the shortest-cycle exclusion rules out only one class of weights. A single optimization per unresolved icosahedral unit-edge skeleton can test all its eligible profiles against unrestricted fractional colorings.",
  "hypothesis": {
    "idea": "At k=3, a branching or disconnected 5–8-edge unit skeleton S may force incompatible overlap requirements on the remaining edges.",
    "why": "Only terminal masks independent in S can receive mass. Their masses must total 7, with marginal 3 at each vertex. On each edge e outside S, the overlap must lie in [3−p_e,4−p_e]. Separating this box from the attainable overlap vectors is equivalent to failure at 7/3, not merely failure of an unscaled coloring.",
    "compute": "Fix S up to symmetry, starting with the fewest independent masks. Jointly optimize eligible labels p_e∈{1,2,3} outside S and coefficients |w_e|≤1. Maximize Σ_e[(4−p_e)w_e−max(w_e,0)]−7t−3Σ_v a_v, subject to t+Σ_{v∈m}a_v≥Σ_{uv⊆m}w_uv for every S-independent mask m; all edge sums omit S. Linearize label products with one-hot binaries. Any positive feasible gap suffices: publish the profile, verify odd girth on its expansion, and check the rational separator against every mask. An exact upper bound of zero instead discharges the whole skeleton."
  }
}
