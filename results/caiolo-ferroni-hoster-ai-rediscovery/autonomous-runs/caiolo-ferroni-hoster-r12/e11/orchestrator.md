{
  "action": "deepen",
  "reason": "A fourth projective subspace gives a controlled test beyond the three-space search: every three-component restriction stays isomorphic, while the number of rank-four flats meeting all four components in rank two can be 5, 1, or 0. This changes flag incidences below the hyperplanes, where the additive erection tests do not apply.",
  "hypothesis": {
    "idea": "Let V=F₂⁴. In V⊕V take the vector matroid on the nonzero vectors of V⊕0, 0⊕V, graph(I), and graph(T). With f=z²+z+1 and C denoting a companion matrix, compare T=diag(C(f),C(f)), C(f²), and C(z⁴+z+1).",
    "why": "A rank-four flat meeting each component in rank two must span W⊕W for a two-dimensional T-invariant W. The first operator has five such W (the lines of F₄²), the second has one, and the irreducible operator has none. This identifies a specific incidence change to test rather than relying on random deletions.",
    "compute": "Compute the three full examples, then vary the fourth component by deleting the points indexed by each two-dimensional W⊂V, retaining one representative per orbit under the centralizer of T. Enumerate flats as ambient subspaces U satisfying U=span(E∩U), and compute H* by the logged A⁻¹Z recurrence. To test higher ranks cheaply, adjoin k=1,…,8 coloops and test truncations of ranks 8 through 8+k, grouping coloop subsets by size. Report a counterexample only with explicit T, deletion, k and rank, the exact H*, and a Sturm count showing fewer nonpositive roots than the degree of its square-free part."
  }
}
