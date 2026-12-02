[
  {
    "idea": "Test the cographic matroids M*(G) of all six simple 4-regular graphs on eight vertices. Compare K₄,₄ first with two copies of K₄ joined by a perfect matching.",
    "why": "Both matroids have 16 elements and rank 9. In K₄,₄ every four-edge bond is a vertex star; in the second graph the matching is also a bond. This changes the cographic circuits while holding rank, size, and vertex degrees fixed.",
    "compute": "Enumerate the graphs as complements of cubic graphs. For each of the 65,536 edge masks F, its dual rank is |F|+1−c(E−F), counting isolated vertices; F is a dual flat exactly when E−F has no bridge. On flat covers, use the §6.1 minimum-edge labeling to count maximal chains by number of ascents, rejecting consecutive ascents and a final ascent. The resulting generating polynomial is G by Theorem 4.9.",
    "progress_signal": "For Q=G/gcd(G,G′), compare its Sturm count on (−∞,0) with deg Q. A deficit, confirmed by recomputing H* via the signed reversed kernel on the same flat masks, certifies failure. Full counts exclude all six graphs, not just K₄,₄."
  },
  {
    "idea": "Search an entire integer family of sparse paving matroids: for r in {7,9,11,13} and p in {17,23,31}, take all r-subsets of {0,…,p−1} as bases except the first m lexicographic r-subsets whose sum is 0 modulo p.",
    "why": "Two excluded sets cannot share r−1 elements, so every prefix defines a matroid. Translation gives exactly binom(p,r)/p eligible sets. Each exclusion changes only the coatoms, making it possible to test every attainable m rather than sample a few densities.",
    "compute": "Write U=U(r,p) and let F* denote the dual right augmented polynomial. Propositions 4.6–4.7 give H*(m)=H*(U)+m[F*(U(r−1,r))−r F*(U(r−1,r−1))]: each exclusion replaces r Boolean coatoms by one U(r−1,r) coatom, and each coatom contributes its F* with multiplier one. Use Proposition 6.9, convert to G, and isolate the real zeros in m of its discriminant and leading coefficient. Sturm-test one admissible integer per intervening cell and every admissible integer breakpoint.",
    "progress_signal": "A deficient root count matters only at an integer m between 0 and binom(p,r)/p. At that m, independently recover G from rank-selected flags by counting chains below the two coatom types; report (r,p,m), G, and the squarefree Sturm count."
  },
  {
    "idea": "Test rank-9 transversal matroids with four classes of interchangeable elements whose allowed matching slots are A={1,2,3}, B={3,4,5,6}, C={6,7,8,9}, and D={1,5,9}. For each class i of slot-set size dᵢ, independently take nᵢ in {dᵢ,dᵢ+1,2dᵢ,16dᵢ}.",
    "why": "D competes for a slot with each other class, whereas A and C share none. Increasing one multiplicity therefore changes flag counts under overlapping Hall constraints at several ranks, rather than modifying only hyperplanes or taking a direct sum.",
    "compute": "For a subset with class counts u, Hall's formula gives rank min_J(|union of slot sets in J|+Σ_{i∉J}uᵢ). Keep profiles for which every available one-element increment raises rank. A flat must have uᵢ<dᵢ or uᵢ=nᵢ, so there are at most 400 profiles per instance. On flat profiles use Z[u,v]=∏ᵢ binom(vᵢ,uᵢ), counting flats of type u below a fixed flat of type v. Ordinary matrix inversion and rank differences then implement the paper's Möbius, reverse, sign, and reduced-kernel operations exactly.",
    "progress_signal": "Extract H* from the bottom-to-top entry for each of the 256 multiplicity tuples. A tuple and a squarefree Sturm deficit for that integer polynomial are a reproducible certificate; full counts add a finite exclusion to the evidence favoring the conjecture."
  }
]
