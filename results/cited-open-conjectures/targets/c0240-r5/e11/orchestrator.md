{
  "action": "deepen",
  "reason": "Test 37, the smallest unresolved modulus. The mean bound makes the search exhaustive: if every nonzero shift adds at least six points, then H≤36/64<2/3. If the minimum is exactly five, at least four opposite shift pairs must attain it; three pairs give at most 42/64.",
  "hypothesis": {
    "idea": "Every B⊆ℤ/37 with H>2/3 admits a binary basis certificate, as at 31, 33 and 35. Search for unrestricted labels rather than imposing order-37 symmetry.",
    "why": "Normalize a shift adding at most five points to 1. Then B has at most five cyclic runs. Fixing the columns on B to the identity also simplifies the certificate search: a shift adding d points imposes only a d×d nonsingularity constraint.",
    "compute": "Enumerate k=1,…,18 and j≤min(5,k) runs. Before affine deduplication, check that the translation-class count at (k,j) is binom(k−1,j−1)binom(36−k,j−1)/j. Compute H exactly. For each survivor search a binary matrix X with rows B and columns G∖B such that X[B∖(B+t),(B+t)∖B] is nonsingular for every nonzero t. Independently verify all translate ranks; duality certifies the complement. If a basis remains unresolved, test B and its complement separately by exact signature tails and second-pin splits. Report a counterexample only with pairwise shift witnesses and an exact family count strictly above the star."
  }
}
