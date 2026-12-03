{
  "action": "deepen",
  "reason": "Target the first unresolved case, r = 4, using exchanges with a maximum independent set. This gives a global constraint that the failed per-vertex occupancy estimate does not use.",
  "direction": "bound",
  "hypothesis": {
    "idea": "In a D-regular K₄-free graph, fix a maximum independent set S and write B_v = N(v) ∩ S for v outside S. Retain each member of S independently with probability q to form T, and let H_T be induced by the outside vertices with B_v ⊆ T. Deterministically α(H_T) ≤ |T|: any larger independent set could replace T in S.",
    "why": "In a putative counterexample the mean of |B_v| is D|S|/(n−|S|) = o(log D). For fixed q, thinning therefore retains many vertices. The obstacle to retaining proportionally few edges is overlap between B_u and B_v on an edge uv. K₄-freeness constrains exactly those overlaps: for each s ∈ B_v, all neighbors u of v with s ∈ B_u form an independent set in N(v) ∩ N(s).",
    "compute": "Use the exact moments E|V(H_T)| = ∑_v q^{|B_v|} and E|E(H_T)| = ∑_{uv} q^{|B_u∪B_v|}, summing outside S. First derive a sufficient overlap-moment bound for some realization to have smaller average degree and strictly smaller normalized ratio αd/(n log d), keeping |T| in the same estimate rather than dividing expectations. Then test whether failure of that bound forces a profitable exchange using the independent common neighborhoods."
  }
}
