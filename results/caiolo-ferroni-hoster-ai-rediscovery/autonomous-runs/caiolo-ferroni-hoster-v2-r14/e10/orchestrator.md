{
  "action": "deepen",
  "reason": "Test abstract rank-4 primals where every choice of coplanar leg pairs defines a matroid. Unlike the projective searches, optimizing a separator over this family returns an explicit graph attaining the worst sign, not a possibly unrealizable extremum.",
  "hypothesis": {
    "idea": "Take k≥4 disjoint legs A_i of sizes s_i≥3 and a simple graph G on the legs. Define N_G by cyclic flats ∅, the A_i, the unions A_i∪A_j for ij in G, and E, of ranks 0, 2, 3, 4 respectively. These satisfy the cyclic-flat axioms: two distinct designated planes meet in at most one leg. Test M=N_G* with unequal leg sizes, so different coplanarity choices affect Γ differently.",
    "why": "The rank-4 line–plane correction gives Γ_G=Γ_empty+Σ_{e in G}Δ_e, where Γ_empty denotes the edgeless model and Δ_e=Γ_{single edge e}−Γ_empty. Thus at any rational t, the exact minimizer of εΓ_G(−t), for ε=±1, includes precisely the edges with εΔ_e(−t)<0. One sign calculation tests every graph on those legs.",
    "compute": "Start with 4≤k≤12, total size ≤60, and two or three distinct leg sizes. Cache increments by endpoint sizes. Seek alternating rational separators using the exact worst signs. Where separation fails, Sturm-test the extremizing graphs and nearby edge counts; every integer count from zero to the available number for each endpoint-size pair is attainable independently. Report a counterexample only with leg sizes, an edge list, and a root deficit verified by twisted-kernel inversion."
  }
}
