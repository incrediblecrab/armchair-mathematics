{
  "action": "deepen",
  "reason": "Order 22 is the first unresolved order. An exhaustive search there can produce a counterexample of minimum order, and the centroid decomposition gives independent counts to check that no trees were skipped.",
  "hypothesis": {
    "idea": "Test whether two of the 5,623,756 nonisomorphic order-22 trees have the same stable principal specialization.",
    "why": "There are 1,842 rooted trees of order 11, so exactly 1,842·1,843/2 = 1,697,403 trees have two centroids. The remaining 3,926,353 have a unique centroid. Pairs from different classes must also be compared.",
    "compute": "Enumerate unique-centroid trees as unordered rooted branches of sizes at most 10 totaling 21. For two centroids, join an unordered pair of rooted order-11 halves A,B and evaluate P_A P_B − L(F_A F_B), subtracting precisely the colorings with equal endpoint colors. Pool both classes by residue at q=3 modulo 998244353, retaining canonical codes; evaluate every tied bucket at q=9 after checking denominator invertibility at both points. For any surviving pair, output both edge lists and compute the integer polynomial D_22(P_T−P_T′). Its degree is at most 231: report a counterexample only if the polynomial is identically zero and the canonical codes differ."
  }
}
