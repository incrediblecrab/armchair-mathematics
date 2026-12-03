{
  "action": "team",
  "reason": "Run three independent checks: verify that Mathlib’s Hausdorff measure gives the intended hyperplane volume; look for a sharp upper bound with the simplex constant; and search for an exact polytopal counterexample using facet determinants.",
  "direction": null,
  "hypothesis": {
    "idea": "Search first among simplices modified by stacking or truncating vertices, using rational coordinates so a strict violation can be certified exactly.",
    "why": "For a polytope with outward facet area vectors a_i, Cauchy’s projection formula identifies its projection body as the sum of the segments [-a_i/2,a_i/2]. Its volume is therefore the sum of absolute determinants over all d-element subsets of the area vectors.",
    "compute": "Recover the benchmark R(T_d) = (d+1)d^(d-1)/(d-1)! from the facet formula. In dimensions 3 and 4, compare the determinant sum directly with R(T_d) times the polytope volume to the power d-1, using rational arithmetic."
  }
}
