{
  "action": "deepen",
  "reason": "Order 28 is the first unresolved order. An exhaustive search tests pairs across centroid classes and branch profiles that the family searches miss.",
  "hypothesis": {
    "idea": "Test whether two nonisomorphic 28-vertex trees have identical stable principal specializations.",
    "why": "The centroid decomposition gives two disjoint classes with checkable counts: 1,479,817,181 unique-centroid trees and 543,625,851 bicentroid trees, for 2,023,443,032 total.",
    "compute": "Enumerate unordered multisets of rooted branches totaling 27 vertices with each size at most 13, then unordered pairs with repetition of the 32,973 rooted 14-vertex halves. Evaluate every tree at q=3 modulo 2^61−1 using the rooted coloring recurrence. Bucket by residue across both classes and all profiles; retest every tie at q=2 modulo the same prime. For any surviving pair, exhibit distinct canonical tree encodings and compare exact stable coefficients at weights 0 through 378 inclusive. Equality through that bound certifies a counterexample; a modular tie alone does not."
  }
}
