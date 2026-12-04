{
  "action": "deepen",
  "reason": "Order 20 is the smallest possible counterexample left by the exhaustive results. A single exhaustive run can resolve that order rather than exclude another restricted family.",
  "hypothesis": {
    "idea": "Two nonisomorphic 20-vertex trees have the same stable principal specialization.",
    "why": "The centroid decomposition gives a coverage check: there should be 564,225 trees with a unique centroid and 258,840 with two centroids, the latter from unordered pairs with repetition of the 719 rooted 10-vertex trees.",
    "compute": "Enumerate unique-centroid trees by branch multisets totaling 19 vertices with each branch of size at most 9; join the rooted halves at their roots for the two-centroid case. Retain canonical codes and bucket the stable specializations at q=3 modulo 998244353 using the rooted recurrence. Split tied buckets at q=9. For every surviving pair, compute the exact integer polynomial D_20(P_T−P_T′), of degree at most 190. Report a counterexample only with both canonical codes and a zero-polynomial certificate; otherwise report the coverage and tie counts."
  }
}
