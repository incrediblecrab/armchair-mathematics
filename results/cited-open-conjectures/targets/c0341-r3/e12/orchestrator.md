{
  "action": "deepen",
  "reason": "Search for a conflict among shortest odd cycles already present in one planar core, rather than gluing more sharp blocks. Weighting the cycles allows more than six to participate, and their common length makes it possible to optimize the subdivision lengths and certificate weights jointly.",
  "hypothesis": {
    "idea": "Some planar subdivision admits no distribution of independent sets that comes close enough to maximizing every shortest odd cycle. Test this first on the unresolved k=3 icosahedral unit skeletons, then on the k=4 prism strata.",
    "why": "Give selected g-cycles nonnegative rational masses λ_C summing to one, and give each vertex the sum of the masses of cycles containing it. Then W=g. For a terminal bit mask m avoiding 11 on unit edges, let d_C(m) count branches of C whose endpoint bits disagree with perfect alternation along that branch. Each such branch needs one 00 edge, and one suffices; all branches can attain these minima simultaneously because their interiors are private. Thus A=(g−min_m Σ_C λ_C d_C(m))/2 exactly. The strict certificate kW>MA is equivalent to M min_m Σ_C λ_C d_C(m)>g.",
    "compute": "Fix k, branch parities and unit edges. Use integer branch lengths, require every odd core cycle to have length at least g, and allow λ_C>0 only when C has length exactly g. Maximize z subject to z≤Σ_C λ_C d_C(m) for every admissible terminal mask, adding a minimizing mask as needed. This has no length–weight products. For any z>g/M, reconstruct the subdivision, clear weight denominators, and verify planarity, odd girth and the exact mask minimum. A non-strict optimum excludes only this certificate class."
  }
}
