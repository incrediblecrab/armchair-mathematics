[
  {
    "idea": "Minimize the number of arcs in a counterexample on a fixed vertex set, then characterize what deleting one arc must repair.",
    "why": "Deleting v→u can improve only v: every other vertex keeps its first neighbors and can only lose second neighbors. Let p count old second neighbors of v reached only through u, and let e be 1 if another path v→z→u exists, 0 otherwise. The deletion loses exactly p second neighbors and gains exactly e.",
    "compute": "In Lean, prove the filter-cardinality identity secondCardAfter + p = secondCardBefore + e. Arc minimality then gives gap(v) + p ≤ 1 + e, where gap is first cardinality minus second cardinality.",
    "progress_signal": "A Lean reduction showing that if ¬P, some counterexample has every gap equal to 1 or 2. At every gap-2 vertex, each outgoing arc has an alternate two-step path and every second neighbor has at least two distinct intermediates."
  },
  {
    "idea": "Search for a counterexample among nonuniform blow-ups of small oriented graphs, testing all fiber sizes at once.",
    "why": "Replace each template vertex i by an independent set of positive size xᵢ and each arc by all arcs between its fibers. Set Mᵢⱼ to 1 for a first neighbor, −1 for a second neighbor, and 0 otherwise. Every vertex in fiber i has first-minus-second cardinality exactly (Mx)ᵢ, so a small template can test graphs of unbounded order.",
    "compute": "Enumerate strongly connected templates on at most five vertices. For each, solve Mx ≥ 1 and x ≥ 1 over the rationals. Scale a solution to integers; otherwise extract a nonzero integer vector y ≥ 0 with Mᵀy ≤ 0.",
    "progress_signal": "A primal solution gives explicit fiber sizes for a Lean counterexample. A dual certificate rules out every blow-up of its template: yᵀMx would have to be both positive and nonpositive. Both outcomes admit exact checks independent of the solver."
  },
  {
    "idea": "Propagate local constraints from a minimum-outdegree vertex, first proving P for minimum outdegree δ ≤ 3.",
    "why": "If a minimum-degree vertex v is bad, every u in its first neighborhood U must point to another vertex of U: otherwise all of u's at least δ outneighbors are second neighbors of v. This is impossible for |U| ≤ 2 when δ > 0. For δ = 3 it forces U to be a directed triangle, with all three vertices pointing to both of v's two second neighbors.",
    "compute": "Formalize the sink criterion for U, then apply it twice. In the triangle case each u in U also has degree 3. Its outneighborhood consists of its cycle successor and the two second neighbors of v. The successor points to both, so this new outneighborhood cannot be a directed triangle; hence u cannot be bad. Handle δ = 0 directly.",
    "progress_signal": "A Lean theorem that any graph with a vertex of outdegree at most 3 satisfies the desired existential conclusion, with no bound on graph order."
  }
]
