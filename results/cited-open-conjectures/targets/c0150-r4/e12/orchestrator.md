{
  "action": "deepen",
  "reason": "Order 28 is the first unresolved order. An exhaustive comparison can either produce a minimum-order counterexample or establish that any counterexample has at least 29 vertices.",
  "hypothesis": {
    "idea": "Test whether two nonisomorphic 28-vertex trees have the same stable principal specialization, including pairs from different centroid classes.",
    "why": "The centroid decomposition gives a census check: expect 1,479,817,181 one-centroid trees and 543,625,851 two-centroid trees, for 2,023,443,032 total.",
    "compute": "Enumerate one-centroid trees as unordered rooted branch multisets of total size 27 with each size at most 13, and two-centroid trees as unordered pairs with repetition of the 32,973 rooted order-14 halves. Verify D_28(3) is nonzero modulo 2^61−1, then pool and bucket the residues from both classes before checking for ties. Regenerate canonical codes for tied trees and filter at a second valid evaluation. For each surviving pair, compute the integer polynomial D_28(q)(P_T−P_T′) exactly. Report a counterexample only with both edge lists, distinct canonical tree codes, and all coefficients zero through the degree bound 378 inclusive."
  }
}
