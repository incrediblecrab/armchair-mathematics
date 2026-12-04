{
  "action": "deepen",
  "reason": "The remaining k=3 icosahedral search need not test every eligible profile. Fractional feasibility is convex in the path labels, so if any profile fails, a vertex of the integer hull of eligible profiles fails. This gives an exact pruning rule before coloring or pricing.",
  "hypothesis": {
    "idea": "Search the unresolved 3–8-unit-edge icosahedral profiles for a failing integer-hull vertex. At such a vertex, every edge labeled 2 or 3 must belong to a tight signed cycle inequality.",
    "why": "On terminal masks, take nonnegative masses totaling 7 with each terminal marginal 3. If r_e is the mass containing both endpoints, the path constraints are p_e−1 ≤ 3−r_e ≤ p_e, linear in the masses and p. Thus two feasible profiles have a feasible midpoint whenever that midpoint is integral. If an interior label lies on no tight cycle inequality, changing it by ±1 gives two eligible profiles: all cycle slacks are integral. The original profile therefore cannot be an integer-hull vertex.",
    "compute": "Generate symmetry representatives with the tight-cycle condition imposed during enumeration. Prune further whenever both p+v and p−v are eligible for a nonzero integer move v, starting with moves on two edges; test eligibility globally even if an endpoint leaves the 3–8 stratum. Solve the exact terminal-mask LP on survivors. For any infeasible survivor, expand the paired paths, verify planarity and odd girth, and extract rational vertex weights with exact maximum independent weight A satisfying 3W>7A."
  }
}
