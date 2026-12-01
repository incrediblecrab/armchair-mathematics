{
  "action": "deepen",
  "reason": "The rank-seven paving certificate rules out varying hyperplane sizes there. A rank-nine shared-axis construction instead lets three restrictions change flags at several ranks, while keeping exact flag counts tractable.",
  "hypothesis": {
    "idea": "Search binary matroids in V = D ⊕ A ⊕ B ⊕ C with summand dimensions (2,2,2,3). Retain all three nonzero vectors of D. In each wing D ⊕ W, retain selected lifts of nonzero vectors of W, requiring their projections to span W. Start with one full wing, one with a single lift per direction, and one with two lifts per direction; vary the lift offsets and the lines determining the two-lift fibers.",
    "why": "Even with the projected directions fixed, two lifts can span a line of D. Aligning or misaligning those lines across wings changes which local flats can occur together in a global flag. This tests an interaction absent from direct sums, not just another density parameter.",
    "compute": "Enumerate each wing's flats by their binary spans U_i. A global flat is exactly a tuple with common trace U_i ∩ D = S, and its rank is Σ dim(U_i) − 2 dim(S), since the wing quotients are independent. Compute flag counts by matching weak local chains along their trace chains and selecting the required global ranks. Screen the resulting gamma quartics by exact Sturm counts on their square-free parts. For any failure, publish the retained columns as nine-bit integers, recompute H* by the defining interval recurrence, and give the exact Sturm certificate for H* itself."
  }
}
