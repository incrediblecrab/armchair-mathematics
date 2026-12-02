{
  "action": "deepen",
  "reason": "Move to rank-four duals. Unlike the rank-three case, the line and plane size histograms omit a potentially decisive statistic: which long lines lie in which large planes. That interaction can be searched exactly without enumerating every dual lattice.",
  "hypothesis": {
    "idea": "A simple rank-four matroid N with long lines concentrated in a few large planes may yield a nonreal pair for H* of N*. Test this against configurations with the same marginal sizes but different line–plane incidences.",
    "why": "At fixed n, let I[a,b] count incidences of an a-point line in a b-point plane. Then a·I[a,b] counts maximal flags with flat sizes (0,1,a,b,n). This catenary data determines the permutation rank-sequence counts linearly; duality reverses and complements each rank sequence. The dual flag counts, and hence the dual Chow polynomial by chain expansion, are therefore linear in I.",
    "compute": "Start at n=9. Recover the linear map on I using nested test matroids: put a generic points on a line, b−a more generically in a plane through it, and n−b more generically outside. Their incidence tables are triangular in (a,b) with positive diagonal. Use the map to screen rank-four line/plane systems, prioritizing those nearest a gamma-root collision. Enforce realizability as a matroid: lines partition pairs, planes are proper and line-closed, and every noncollinear triple spans exactly one plane. For any apparent failure, publish the labeled lines and planes, recompute H* by unaggregated Möbius and reduced-kernel inversion, and certify the root deficit by exact square-free Sturm count. A failed common separator alone does not count."
  }
}
