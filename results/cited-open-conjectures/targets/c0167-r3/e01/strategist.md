[
  {
    "idea": "Join two cliques by a rectangular cut rather than a bridge: take K_k and K_(k+h), select a and b vertices respectively, and add all ab edges between the selected sets.",
    "why": "At fixed ab, a thin rectangle concentrates the degree increase on fewer vertices. This can lower R while letting a second eigenvector put little weight on those vertices. The paper's single bridge does not test this tradeoff.",
    "compute": "Take k=2^j for 4≤j≤14, h in {0,1,⌊√k⌋}, and gateway sizes among powers of two below their clique size. The four gateway/interior cells give an integer adjacency quotient; all remaining eigenvalues are −1. Sum R exactly over cell pairs using their edge counts and degrees.",
    "progress_signal": "Compare rectangles with the same ab but different aspect ratios. A strict hit has a rational q with R<1+q and at least two quotient eigenvalues above q, certified by radical bounds and a Sturm count. A gap tending to zero from above is not a hit."
  },
  {
    "idea": "Search line graphs of a five-cycle with three unequal hubs. Start with C5, optionally add one chord, and attach k, k+h, and r leaves at three distinct cycle vertices. Test the line graph, not the source graph.",
    "why": "Any counterexample must satisfy 2m−λ₁²−λ₂²<2λ₂+1, by Theorem 2 and AM–GM. Line graphs keep the least eigenvalue at least −2, while large leaf groups create cliques that can support two large positive eigenvalues. The induced C5 distinguishes this family from any union of two cliques with a cut between them.",
    "compute": "Try all hub placements, k in {8,32,128,512}, h in {0,1,2}, and r in {1,⌊√k⌋,k/2}. For the source incidence matrix B, line adjacency is BᵀB−2I. Count eigenvalues above q by counting those of BBᵀ above q+2, collapsing identical leaves; omitted leaf-difference modes have eigenvalue 1 in BBᵀ. For R, each source edge uv has line degree d_u+d_v−2; count incident edge pairs at each source vertex.",
    "progress_signal": "Crossing the necessary trace threshold is informative but does not refute #643. For any crossing, retain the source parameters and test R<1+q≤1+λ₂ with exact rational bounds."
  },
  {
    "idea": "Look for a wiring effect at fixed R. Search connected graphs with two degrees (d,D) in {(4,9),(4,16),(9,16)}, retaining a triangle and an induced claw. The claw excludes both preceding graph classes.",
    "why": "If b edges join unlike degrees, then R=n/2−b(1/√d−1/√D)²/2. Thus R is rational here, and rewiring at fixed b can raise λ₂ without changing the target at all.",
    "compute": "Use n in {20,26,34,36} and graphical degree sequences with 4, ⌊n/2⌋, or n−4 vertices of degree D. From several connected realizations, try degree-preserving two-edge switches that keep b fixed, favoring larger λ₂. For each retained candidate, clear denominators in A−(R−1)I and compute its exact inertia.",
    "progress_signal": "Two strictly positive pivots in a diagonal congruence form certify a counterexample; save the edge list, b, and inertia. One positive eigenvalue plus a zero is only equality. Without a strict crossing, the paper's evidence still favors the conjecture."
  }
]
