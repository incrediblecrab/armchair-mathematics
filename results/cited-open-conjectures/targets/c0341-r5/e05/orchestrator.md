{
  "action": "deepen",
  "reason": "Eight odd faces is the first unresolved case in the k=3 facial reduction. The search is finite, and planarity reduces the odd-girth test to 56 three-face inequalities.",
  "hypothesis": {
    "idea": "An eight-face 9-angulation may impose incompatible fractional coloring constraints on its branch vertices at 7/3.",
    "why": "In the eight-vertex dual, each vertex has weighted degree 9, so a cut has odd weight exactly when its shore has odd cardinality. Up to complements, only singleton and triple shores matter. Singleton cuts already weigh 9; a triple cut weighs at least 9 exactly when its internal edge weight is at most 9.",
    "compute": "Enumerate bridgeless cubic plane maps on 12 vertices, including parallel edges. Assign nonnegative integer edge lengths modulo map symmetries, enforcing the dual degree and triple constraints. Contract zero lengths, expand positive lengths as paths, and retain valid simple graphs. Screen by exact (7:3) branch coloring. For each failure, test a rational distribution on branch subsets with each vertex marginal 3/7: on a length-h path, disagreement probability for even h, or agreement probability for odd h, must be at most h/7. Report a counterexample only after extracting integer vertex weights, computing their exact maximum independent weight A, and verifying planarity, odd girth, and 3W>7A on the expanded graph."
  }
}
