{
  "action": "team",
  "reason": "The first sweep settled several symmetric families. Test three constructions that change the flag counts in different ways, rather than enlarging parameter ranges already covered.",
  "hypothesis": {
    "idea": "Test independently: (1) asymmetric 2-sums of projective geometries; (2) repeated principal extensions on two overlapping, incomparable coordinate flats of a Boolean matroid; (3) paving matroids with exceptional hyperplanes of two different sizes.",
    "why": "The 2-sum deletes the shared point retained in the parallel-connection tests. In the extension family, overlap and the two extension counts can vary separately. Paving gives the cheapest broad search: at fixed rank and ground-set size, the dual Chow polynomial is affine in the hyperplane-size counts, since each strict flag meets at most one hyperplane.",
    "compute": "Prioritize ranks 5–8. For 2-sums vary both factor ranks and field orders; for extensions vary the overlap and add points to the current closures of the two flats. For paving use explicit block systems with pairwise intersections of size at most r-2; take as bases the r-subsets contained in no block. Compute G from CH*=A and screen quadratics and cubics by exact discriminant, using square-free Sturm counts for higher degrees. For any failure, record the construction and parameters and independently recompute H* from the signed reversed characteristic kernel before claiming a counterexample."
  }
}
