{
  "action": "deepen",
  "reason": "The last certificate works whenever the host has a spanning 2-factor. Test a host where parity forbids one. This defeats the certificate for every twist, and the graph splits into three lobes whose exact coloring constraints can be computed independently.",
  "hypothesis": {
    "idea": "Take three copies of K4, subdivide one edge in each, and join the three subdivision vertices to one new hub. Apply epoch 10's tripled-host J₅−{a₀,a₂} replacement to all 24 edges, allowing arbitrary terminal bijections at both ends. Test whether three twisted lobes can impose incompatible constraints at the hub of this 480-vertex cubic graph.",
    "why": "Each five-vertex host lobe has only one edge leaving it, so a perfect matching would have to use all three hub edges. Thus no perfect matching exists, and the previous assignment of spoke words to a matching and cycle words to its complement is impossible. This rules out only that template, not an unrestricted coloring.",
    "compute": "Split each of the three hub copies into separate leaves for its three incident joins. For each tested lobe twist, enumerate the feasible boundary records: at each leaf record the join color and the set of strong colors on other edges at its neighbor. Three records glue exactly when, at each hub copy, the three join colors are distinct and each strong join color is absent from the other two neighbor sets. Search triples of lobe tables for incompatibility, retaining explicit twists. For any failure, reconstruct the full graph and produce a checkable unrestricted UNSAT proof using the line-graph distance clauses."
  }
}
