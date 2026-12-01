[
  {
    "id": "H1",
    "idea": "Search rank-6 matroids with the same flats through rank 4 but six different ways to merge hyperplanes. Start with Q = U_{2,3} ⊕ U_{2,4} ⊕ U_{2,6} ⊕ U_{2,9}. A merge of type ij selects one point in each of blocks i,j and takes both other blocks in full; call this set H. Never reuse a selected point.",
    "why": "Unlike a paving merger, H contains triangles, and its flag counts depend on which two lines it contains in full. The six corrections need not preserve the same quadratic separator. Rank 6 gives a sharp target: the paper's nonmatroid example has gamma polynomial 4+19z+23z² and misses real-rootedness by a discriminant of only −7.",
    "compute": "Set r_M(X)=min(5,r_Q(X)) if X lies in a selected H, and min(6,r_Q(X)) otherwise. This defines a matroid: distinct selected Q-flats intersect in rank at most 4, so an independent 5-set is constrained by at most one H. Enumerate the six nonnegative multiplicities m_ij subject to their incident sums not exceeding the block sizes; these bounds suffice to assign distinct points. Compute G_empty and the six single-merge gamma polynomials G_ij by Theorem 4.9. Only rank-5 flats change, and a flag uses at most one, so G_M=G_empty+Σm_ij(G_ij−G_empty). Minimize (g₁²−4g₀g₂)/g₁² exactly over the feasible vectors.",
    "progress_signal": "A negative minimum gives explicit merge multiplicities. Assign points in block order, independently recompute H* by Theorem 4.1, and report it with the integer discriminant. A nonnegative exact minimum excludes the entire packing family, not just its individual merges."
  },
  {
    "id": "H2",
    "idea": "Test whether the circular order of two binary cycle constraints matters on a seven-spoke wheel. Over F₂ take spoke columns (e_i,0) and rim columns (e_i+e_{i+1},c_i), with indices modulo 7 and two-bit labels c_i.",
    "why": "Two facial triangles carrying the same nonzero label are individually independent, but their symmetric difference is dependent. Moving them from adjacent to separated rim positions changes that dependency from four edges to six without changing the label histogram. This varies crossing circuits rather than the number of relaxed hyperplanes.",
    "compute": "Write a=(1,0), b=(0,1), c=a+b. Enumerate circular orders of the multisets {0,0,a,a,b,b,c} and {0,0,0,a,a,b,c}, identifying dihedral symmetries and invertible relabelings of the two bits. Each matrix has rank 9 and only 14 columns. Tabulate ranks on the 2¹⁴ subsets by binary elimination, extract flats, and use Propositions 4.6–4.7 to compute H* and its gamma polynomial G of degree at most four. Count negative roots of G/gcd(G,G′) by exact Sturm variations.",
    "progress_signal": "Fewer negative roots than the square-free degree certifies nonreal roots because G has positive constant and nonnegative coefficients. Report the circular word, H* independently recovered from flag counts, and the Sturm variations. If every word passes, test whether one set of rational cuts separates the roots for both histograms."
  },
  {
    "id": "H3",
    "idea": "Test all six orders of a matroid free product with three contrasting factors: the affine cube A with binary columns (1,v) for v in F₂³, a long line L=U_{2,m}, and a circuit C=U_{k−1,k}.",
    "why": "In a free product, missing rank in an earlier factor can absorb nullity in a later one, but not conversely. A long line supplies up to m−2 units of nullity; a long circuit supplies only one. Moving the cube between them changes which of its affine-plane dependencies survive at intermediate flats while keeping the total rank and ground-set size fixed.",
    "compute": "Take k in {6,10} and m in {k−2,k+2,2k}. For each order apply the free-product rank formula recursively: r_{P□Q}(X⊔Y)=r_P(X)+r_Q(Y)+min(r(P)−r_P(X), |Y|−r_Q(Y)). Compress subsets by their sizes in L and C and their affine orbit in A: the cube has just ten subset orbits, since only size four splits into planes and bases. Test flatness by one-element additions, count lower-flat incidences with binomial multiplicities in L and C, and compute H* by Propositions 4.6–4.7. Sturm-test each square-free gamma polynomial.",
    "progress_signal": "A root-count deficit gives a specific factor order and parameters; report the expanded H*, verify it by Theorem 4.9, and give the exact Sturm certificate. If all pass, isolate roots to decide whether the six orders share an interlacer at each fixed (k,m). Losing an interlacer alone is not a counterexample; the evidence so far favors the conjecture."
  }
]
