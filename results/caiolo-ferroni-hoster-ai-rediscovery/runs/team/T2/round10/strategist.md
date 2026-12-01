[
  {
    "id": "H1",
    "idea": "Test the proposed 75-vertex graphs G_s both without and with the edge between their two terminals. Start with s = 8, 24, 40, 56, 68, 72.",
    "why": "The endpoint interlacing failure identifies two incompatible root scales, not a counterexample. Adding the terminal edge gives a controlled change: in Theorem 6.6 its correction flats must leave both terminals singleton, since every other vertex is adjacent to both. Thus the correction terms come from the dense block, while the deletion term still sees all the sparse paths.",
    "compute": "For each actual graph compute H exactly by connected-partition contraction. For a connected n-vertex graph, Propositions 4.6–4.7 give H(G)=(-x)^(n-1)−Σπ (-1)^d(1+x+⋯+x^d)H(G/π), summing over nondiscrete connected partitions with d=n−|π|; H(K₁)=1. Track the blocks containing the terminals and the two ends of the missing clique edge; the unmarked blocks are clique blocks or singleton leaves, countable by Stirling and multinomial coefficients. Separately, for the two endpoint gamma polynomials A,B, remove their gcd and use critical values of −A/B to bracket a positive rational weight with a Sturm-certified bad mixture.",
    "progress_signal": "For an actual graph, publish its parameters, exact H, and a negative-root Sturm count below the square-free degree of its gamma polynomial. A bad endpoint mixture is only a diagnostic. If both edge choices pass throughout the sweep, the evidence still favors the conjecture."
  },
  {
    "id": "H2",
    "idea": "Construct a pencil of actual rank-seven matroids by adding m generic points on a line invisible in a binary representation. Take as old columns all seven nonzero vectors in ⟨e₁,e₂,e₃⟩, the four vectors e₄,…,e₇, and bᵢ=eᵢ+eᵢ₊₃+eᵢ₊₄ for i=1,2,3. Start with L=⟨u,v⟩, u=e₁+e₄, v=e₂+e₆.",
    "why": "The old spans ⟨e₁,e₂,e₄,e₆⟩ and ⟨b₁,b₂,e₅⟩ intersect exactly in L, which contains no old column. A new point therefore changes flags through incomparable old flats of different ranks. Unlike a formal mixture, every integer m≥2 is realized by the columns u+tʲv, 1≤j≤m, over F₂(t).",
    "compute": "For old subset span W and k selected new columns, use rank dim(W)+min(k,2−dim(W∩L)). Compute g₂ and g₃ by flat flags. For m≥2 a flat contains zero, one, or all new points, and a chain can distinguish at most one of them. Hence exactly gₘ=g₂+(m−2)(g₃−g₂). Isolate the real roots of the cubic gamma discriminant as a polynomial in m, of degree at most four. Repeat for twelve binary lines missing the old columns, prioritizing those contained in the most inclusion-minimal old spanning flats.",
    "progress_signal": "A negative discriminant at an integer m≥2 gives an explicit matrix and a nonreal pair; independently reconstruct H=(1+x)⁶gₘ(x/(1+x)²) by subflat recursion. If negativity occurs only between integers, it does not count. Exact sign intervals and checks at degree drops can instead exclude every m≥2 for each tested line."
  },
  {
    "id": "H3",
    "idea": "Truncate the direct sum PG(4,q) ⊕ PG(4,q²) to rank seven. The truncation forces the two components to compete for the last rank of a proper flat, rather than nesting one geometry inside the other.",
    "why": "There is an exact tie to target: maximal flags through rank-six flats of component dimensions (2,4) and (3,3) both have count of leading order q²⁷, higher than every other split. The two flag types have different interleavings. Neither disappears asymptotically, although the tie alone says nothing about the roots.",
    "compute": "Compute the cubic g symbolically in q. A proper flat of type (i,j), i+j<7, has multiplicity [5 choose i]_q [5 choose j]_(q²); within it, replace the two upper indices by i,j to count subflats. Apply Propositions 4.6–4.7 on these types with one new rank-seven top. Isolate the positive roots of disc_z(g) and test its sign on each interval. Then vary the two component ranks independently over {4,5,6} and the second field size over {q²,q³}, keeping truncation rank seven.",
    "progress_signal": "A negative discriminant interval containing a prime power q gives a concrete matroid parameter; publish the specialized H and integer discriminant after a flag-count cross-check. Conversely, proving the discriminant positive for all q≥2 rules out an entire infinite family, not just the sampled field sizes."
  }
]
