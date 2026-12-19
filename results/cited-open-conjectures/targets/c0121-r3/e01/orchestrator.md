{
  "action": "swarm",
  "reason": "Only one expansion needs to fail: in a cluster containing the factors of M, its expansion is a single monomial, so every slice is both log-concave and unimodal.",
  "hypothesis": {
    "idea": "Prioritize products of distinct compatible diagonals with unequal multiplicities. A coefficient dip may appear when their expansions are multiplied even if neither factor has a failing slice.",
    "why": "Product coefficients count decompositions of an exponent among the factors. Fixing all but one coordinate can leave different numbers of decompositions at three consecutive exponents; the individual factors' slice inequalities do not settle that comparison.",
    "compute": "Use polygon triangulations with boundary edges set to 1 and exact Ptolemy arithmetic. In parallel: enumerate all seed–monomial pairs in A4 and A5 through total degree 5 modulo simultaneous dihedral symmetry; test higher unequal powers of compatible pairs in those ranks; and test low-degree products in A6 and A7 with initial triangulations containing internal triangles. Group exponent vectors by all coordinates except j, retaining missing powers as zeros. Check both the adjacent-triple inequality and unimodality independently. For a hit, return the labeled triangulation, diagonal multiset, fixed exponents, and exact coefficients witnessing failure."
  }
}
