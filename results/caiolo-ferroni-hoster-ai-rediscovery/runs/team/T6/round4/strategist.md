[
  {
    "id": "H1",
    "idea": "Test K₇ at q=8, then K₇ minus one edge at q=7, by counting flags through a fixed retained point rather than enumerating the entire rank-six lattice.",
    "why": "The large-field evidence favors the conjecture, but its spanning argument does not apply here. At q=7, deleting one edge permits its endpoints to have equal colors, breaking the coordinate-sum constraint that lowers the rank for K₇. This gives a controlled comparison where the actual spans matter.",
    "compute": "Generate the projective proper colorings and check their rank. K₇ at q=8 has one vertex-symmetry orbit of 720 points; K₇ minus an edge at q=7 has two orbits, distinguished by equality of the endpoint colors. For each orbit O with representative p, project from p, retaining point multiplicities. Keep exactly the quotient subspaces spanned by their projected points; even at q=8 there are only 617894 ambient subspaces in dimension five. For each nonempty rank set, count flags through p by dynamic programming, weighting each by |O|/|F_min|, where F_min is its smallest original flat. Summing over orbits counts every flag once by double counting its possible marked points. Invert the flag counts and apply Theorem 4.9.",
    "progress_signal": "For Γ=a+bt+ct², report the graph, field, exact H*, and b²−4ac. A negative value, independently checked by flat recursion, certifies a counterexample. Otherwise, an exact ratio 4ac/b² above the K₇,q=37 benchmark would show that loss of spanning moves the search toward failure."
  },
  {
    "id": "H2",
    "idea": "Search duals of simple rank-three matroids with several long lines of unequal sizes. Screen line-size histograms before constructing any point-line incidence structure.",
    "why": "In the dual, different line lengths change flags at different ranks, unlike repeated circuit-hyperplane relaxations. The changes are additive: a complement whose cyclicity or rank differs from the uniform case contains at least three points of one line and at most one point outside it. Two nested exceptional complements cannot involve different lines, since distinct lines share at most one point.",
    "compute": "For n=10 through 14, let G₀ be Γ of U_{n−3,n}, and G_m be Γ of the dual of the rank-three matroid with just one line of size m≥3 and all remaining lines of size two. Compute G_m by grouping subsets by their sizes inside and outside that line. The chain observation and Theorem 4.9 give Γ=G₀+Σℓ_m(G_m−G₀) for line counts ℓ_m. Screen all nonnegative histograms satisfying Σℓ_m binom(m,2)≤binom(n,2), prioritizing two distinct lengths of at least four. For each non-real-rooted candidate, search for subsets of the prescribed sizes with no repeated pair; all unused pairs become two-point lines.",
    "progress_signal": "A realized packing gives an explicit matroid: publish its line list, recompute H* from the dual rank oracle, and give a Sturm count on square-free Γ smaller than its degree. An unrealizable histogram is not a hit. Ruling out every failing histogram at a fixed n would exclude all duals of simple rank-three matroids at that size."
  },
  {
    "id": "H3",
    "idea": "Compare binary matroids formed from the same number of disjoint spread components but with different cross-ratios, starting with five slopes in GF(16).",
    "why": "A subfield produces a concrete difference in intermediate flats without changing rank or point count. The slopes GF(4)∪{∞} retain every nonzero point of GF(4)², a full rank-four binary flat. Replacing the two nontrivial subfield slopes by a primitive element and its square removes points from that flat. The cubic Γ can therefore be tested against a change in flag incidences, not just density.",
    "compute": "For K=GF(2^s), s=3,4, work in K² over GF(2). For each selected slope λ retain all (u,λu) with u≠0; for ∞ retain (0,u). Test all slope sets of sizes 4 through 6 modulo projective semilinear equivalence. Precompute binary subspace containment modulo simultaneous nonzero K-scaling, which preserves every slope set. For each selection keep a subspace exactly when its retained points span it, then compute H* by Propositions 4.6–4.7. The largest ambient lattice has 417199 subspaces before symmetry reduction.",
    "progress_signal": "A negative quadratic or cubic discriminant gives an exact non-real-root certificate; record the field modulus, slopes, and H*. If none fails, rational separators shared by all slope sets of a fixed size would show that even the subfield-induced change in flats preserves the same root intervals."
  }
]
