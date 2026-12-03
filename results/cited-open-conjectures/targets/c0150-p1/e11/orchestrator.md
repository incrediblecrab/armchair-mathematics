{
  "action": "deepen",
  "reason": "The reported checks favor the conjecture through 27 vertices but do not prove it. Order 28 is the first unresolved case, and its two centroid classes can be searched independently without missing a collision.",
  "hypothesis": {
    "idea": "Test whether two nonisomorphic 28-vertex trees have identical stable principal specializations.",
    "why": "A double pole at a primitive 14th root detects a balanced edge. Within either centroid class, the residues at primitive roots of orders 27 and 26 determine the leaf count and the number of leaves adjacent to degree-two vertices. These are safe batch boundaries.",
    "compute": "For the balanced class, join all unordered pairs, with repetition, of the 32,973 rooted 14-vertex trees; expect 543,625,851 joins. For the unique-centroid class, enumerate sorted multisets of rooted branches of sizes at most 13 summing to 27; expect 1,479,817,181 trees. Within each safe batch compare all F_T(2) modulo 2^61−1, including across different branch-size profiles. For every tie, check distinct canonical tree codes and compare the exact polynomials (∏_{j=1}^{28}(1−q^j))F_T(q), of degree at most 378. Report a counterexample only with both trees and their common polynomial."
  }
}
