{
  "action": "swarm",
  "reason": "Start with families where lattice-point counts and triangulation certificates can be computed independently. Include non-star triangulations: requiring a flag sphere whose h-polynomial equals h* would unnecessarily narrow the search.",
  "hypothesis": {
    "idea": "Search in parallel among stable-set polytopes of perfect graphs with equal-sized maximal cliques, bipartite edge polytopes, and alcoved polytopes with their standard triangulations. Separately check known Gorenstein examples with negative gamma coefficients for a quadratic triangulation.",
    "why": "The first family supplies Gorenstein candidates, the alcoved family supplies candidate triangulations, and known negative-gamma examples reverse the search. None of these starting points alone certifies a counterexample.",
    "compute": "For each explicit candidate, work in its affine lattice and compute L_P(k) for 0 ≤ k ≤ d. Recover h* from the Ehrhart series, check palindromicity, and expand in the gamma basis using its actual degree. For any negative coefficient, certify the triangulation with explicit lifting weights and lower facets, checking normalized volume one and that every minimal nonface has size two; alternatively certify a squarefree quadratic initial ideal for the full lattice-point configuration."
  }
}
