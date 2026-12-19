{
  "action": "team",
  "reason": "Search first where the inductive theorem does not settle the question. Rank three is a useful starting point: niceness has an exact point-line test, and the coefficient of t rules out every base region with more than three walls.",
  "hypothesis": {
    "idea": "Test three sources in parallel: published real nice arrangements not known to be inductively factored; rank-three subarrangements of H3; and rank-three arrangements dual to subsets of a small rational point grid.",
    "why": "In projective dual coordinates a rank-three nice partition has a singleton O and two other colors. Independence says no line through O meets both colors. The remaining niceness test is that every line spanned by the points and avoiding O contains exactly one point of at least one color. This permits an exact search without assuming a partition in advance.",
    "compute": "For each survivor, record explicit normals and a partition, verifying incidences by exact determinants. Enumerate all feasible chamber sign vectors. For every three-wall base B up to verified symmetry, compare its Hamming-distance histogram with the proposed product. If they agree, test the lattice condition: two regions with two distinct minimal common upper bounds certify failure. A counterexample must account for every base, not just one bad choice."
  }
}
