{
  "action": "deepen",
  "reason": "The intact Dowling tests cover only complete graphs. Deleting whole edge classes lets a dense clique and a sparse region contribute on different scales, while graph contraction still gives an exact recurrence. This makes an exhaustive graph screen more informative than another rank extension.",
  "hypothesis": {
    "idea": "For a simple graph G on n vertices and integer m≥1, take the complex vector matroid on all e_i and all e_i−ω^a e_j for ij∈E(G), 0≤a<m, where ω is a primitive mth root of unity. Test every unlabeled graph on 5–7 vertices, then clique pairs sharing a vertex or edge and cliques joined by paths on 8–12 vertices.",
    "why": "A flat is specified by a zero set Z and a partition π of V(G)\\Z into k blocks, each connected in G−Z, with m^(n−|Z|−k) choices of relative phases. Its upper interval is the lattice for the simple graph (G−Z)/π, independent of those phases. Thus one symbolic calculation per graph covers every integer m, including the large-m regime where the dense and sparse regions differ most.",
    "compute": "Write H_G for the dual Chow polynomial. With S_uv=(−1)^ρ and T_uv=(−x)^ρ, the defining kernel is T⁻¹S, so (S−xT)H*=(1−x)T. Hence H_G=(−x)^n+Σ (−1)^(d+1)(1+x+⋯+x^d)m^(n−|Z|−k) H_{(G−Z)/π}, summing the flat types above with d=n−k>0; H_empty=1. Memoize by graph isomorphism type. Convert to gamma form and isolate the real zeros in m of its discriminant and leading coefficient; use exact Sturm counts at integer representatives of each region and check integer boundary values separately. For any failure, report G and m, rebuild H* by Möbius inversion on the explicit lattice, and give the square-free Sturm root deficit."
  }
}
