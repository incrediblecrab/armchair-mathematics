{
  "action": "deepen",
  "reason": "Test n=10 without assuming a paired core or parallel rows. Unlike n=15, its CRT decomposition leaves only four fibers, and the zero-sum condition on their occupancies reduces to a single parity rule.",
  "hypothesis": {
    "idea": "Search for a 21-point counterexample in C₁₀² ≅ F₂² × F₅² by separating the shapes of the four parity fibers from their relative translations.",
    "why": "For ten selected points, the F₂² sum vanishes exactly when the four fiber counts are all even or all odd. For each such count vector, if the attainable F₅² sums from two fibers and those from the other two have cardinalities totaling more than 25, cancellation is forced for every relative translation.",
    "compute": "Enumerate sorted fiber sizes totaling 21; every permutation of the four parity labels is affine. Enumerate fiber shapes up to translation, retaining their orientations, and cache their restricted j-point sumsets as 25-bit masks. Apply the cardinality test to prune shape tuples. For survivors fix one translation to zero and restore all relative offsets: translating fiber i by t shifts its j-point mask by jt. Reject a placement whenever an admissible count vector gives intersecting opposite pair-sum masks. For any survivor, output its 21 coordinates modulo 10 and independently certify D₁₀(0)=0 by exact subset-count DP. If the search is incomplete, report the remaining size profiles rather than claiming exclusion."
  }
}
