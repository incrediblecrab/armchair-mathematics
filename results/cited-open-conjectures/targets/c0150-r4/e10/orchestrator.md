{
  "action": "deepen",
  "reason": "Order 26 is the smallest unresolved order. An exhaustive comparison can either produce a minimum-order counterexample or extend the verified range through 26.",
  "hypothesis": {
    "idea": "Test whether two nonisomorphic order-26 trees have identical stable principal specializations, including pairs from different centroid classes.",
    "why": "The census has two independently checkable counts: 201,837,109 trees with one centroid and 77,956,341 with two. Comparing the classes separately would miss cross-class collisions.",
    "compute": "Enumerate unordered multisets of rooted branches of sizes at most 12 totaling 25 for the one-centroid class. For the two-centroid class, join each unordered pair with repetition of the 12,486 rooted order-13 halves. Compute P_T(3) modulo 2^61−1 by the rooted recurrence and bucket all 279,793,450 residues together, using disk partitions if needed. Recover canonical tree codes for every tie and test at q=9 with denominators checked. For each surviving pair, compare exact coefficients through degree 325 inclusive: D_26 clears the difference and its numerator has degree at most 325. Report a counterexample only with both tree codes and this exact certificate."
  }
}
