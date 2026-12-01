[
  {
    "id": "H1",
    "idea": "Build a rank-five truncation with 35 independently switchable hyperplanes, so rigidity is ruled out before searching. Let R be the graphic matroid of a four-clique joined by all 16 cross edges to a four-vertex path. Start with the rank-six truncation of R.",
    "why": "For each unordered 4|4 vertex cut, its internal edges form a rank-six R-flat H. Replace all rank-five R-flats inside H by the single hyperplane H. Distinct balanced cuts cross in four nonempty cells, so their internal-edge sets intersect in rank at most four. Thus no independent five-set is covered twice, and the erection criterion permits every subset of switches. The clique and path give different flag contributions without changing the lower flats.",
    "compute": "Enumerate flats as connected vertex partitions. Use Theorem 4.9 to compute the baseline G=A+Bt+Ct² and the change from one switch of each type. Changes add because only flags containing rank five change. Group cuts by the unordered pair of induced graphs: the six type multiplicities are 1,8,8,6,6,6. Evaluate B²−4AC on all 55,566 type-count vectors, representing all 2^35 labelled choices.",
    "progress_signal": "A negative minimum gives an explicit switch set, the exact polynomial A(1+x)^5+Bx(1+x)^3+Cx²(1+x), and its certificate. A nonnegative minimum excludes the entire family; the maximum of 81A−9B+C separately tests whether the old −1/9 separator survives genuine erection freedom."
  },
  {
    "id": "H2",
    "idea": "Test the rank-seven bicircular matroid of a seven-cycle whose edge i is replaced by m_i≥2 parallel graph edges. Vary the seven bundle sizes independently, not just their sum.",
    "why": "Two doubled bundles can support independent cycles in separate components, but joining those components creates a dependency. Thus the cyclic placement of large bundles changes which flags coexist. Unlike parallel elements of a matroid, two edges of one bundle are independent here.",
    "compute": "Use rank(X)=7 minus the number of acyclic components of the spanning subgraph X, counting isolated vertices. A flat takes zero, one, or all edges of each bundle; retain precisely the patterns passing the rank-increase test. In a nested chain, each bundle visited as a singleton contributes exactly one choice factor m_i. Hence the full cubic G is multiaffine in the sizes and is determined by the 128 flag computations on {2,3}^7. Form its exact discriminant Δ, test all placements in {2,3,8,64}^7, and expand Δ in the variables m_i−2.",
    "progress_signal": "A tuple with Δ<0 gives a counterexample upon reporting its exact G and H*=(1+x)^6G(x/(1+x)²). Conversely, nonnegative coefficients in the shifted discriminant with positive constant would certify every integer tuple, not just the sampled placements. A negative expansion coefficient alone is not a failure."
  },
  {
    "id": "H3",
    "idea": "At fixed high rank, vary only the flats lying entirely in a projection kernel. Over GF(q), take the eight base columns (1,j,0) for 0≤j≤4 and (0,0,1),(1,0,1),(1,1,1). Replace each column v by all (v,u) with u in U=GF(q)^k, then add one pure kernel column per projective point of a fixed h-dimensional subspace A of U.",
    "why": "Changing h leaves the spans of all flats with nonzero projection, and their mutual inclusions, unchanged. It changes which chains can begin with pure kernel flats. This tests whether adding those initial flag segments can cause a root collision while the rank and the rest of the lattice stay fixed. The five-point base line makes the projected lower intervals nonuniform.",
    "compute": "Use q=5,7,11, 2≤k≤12 and 0≤h≤k without materializing the columns. Index a mixed flat by its projected base flat F, kernel dimension d and intersection dimension i with A. Inside it, the multiplicity of a mixed type (J,c,b) with nonempty J⊆F is [i choose b]_q [d−i choose c−b]_q q^((i−b)(c−b)+(d−c)rk(J)), using Gaussian binomials. Pure subflats of dimension c have multiplicity [i choose c]_q. Apply Propositions 4.6–4.7 by type and read off H* at the top type (E,k,h); one table per field serves every k,h.",
    "progress_signal": "Report q,k,h and the exact H* if the square-free part of G has fewer negative roots by Sturm count than its degree. If all pass, test for common rational separating cuts across h at each fixed q,k. Such cuts would strengthen the current evidence favoring the conjecture; losing a common cut alone would not refute it."
  }
]
