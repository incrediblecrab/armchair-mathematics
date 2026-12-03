{
  "action": "deepen",
  "reason": "The Klein-four search reached zero multiplicities in all three tested middle degrees. Changing the lattice while keeping the hull fixed preserves every fixed-vertex face witness, so this tests whether a zero can become negative without reopening the face search.",
  "hypothesis": {
    "idea": "A face-valid Klein-four binary hull may have a negative multiplicity in its vertex-generated lattice or an invariant index-two extension of that lattice, even though it is effective in the original coordinate lattice.",
    "why": "The vertex-generated lattice retains every vertex but can remove points from higher dilates. Adding selected half-lattice cosets back can change the three involution traces unequally. The full four-character transform detects whether those changes cross the effectivity boundary.",
    "compute": "For each of the 49 symmetry representatives, take both B = Z-span(vertices) and B = Z^6; the hulls contain 0. Enumerate all G-invariant subspaces U of B/2B, including zero, and test L_U = {y/2 : y in B, y mod 2B in U}. Batch the exact counts: for each g and 0 <= m <= 5, tally g-fixed y in B intersect 2mP by residue modulo 2B, then sum the bins in U. Multiply the resulting series by (1-t)det(I-t rho(g)) through degree 5 and compute each multiplicity as one quarter of the character-weighted sum of the four traces. For any negative entry, independently recount in a basis of L_U and retain the vertices, action matrices, face-orbit witnesses, and exact counts through the failing degree."
  }
}
