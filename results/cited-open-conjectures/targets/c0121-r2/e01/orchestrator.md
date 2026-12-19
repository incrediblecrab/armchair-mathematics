{
  "action": "swarm",
  "reason": "A single bad slice suffices: in a cluster containing the monomial, its Laurent expansion is one term, so it is both log-concave and unimodal. There is no need to test pairs of initial seeds.",
  "hypothesis": {
    "idea": "Search products of distinct compatible diagonals, especially when both cross several of the same initial diagonals. Include unequal powers and initial triangulations with internal triangles.",
    "why": "In a product, different tuples of Laurent terms can contribute to the same exponent. This can change the relative heights of neighboring coefficients in ways that tests of individual variables or their powers would miss.",
    "compute": "Use the (n+3)-gon with boundary edges set to 1. Enumerate initial triangulations up to dihedral symmetry and compute diagonal expansions by exact Ptolemy recurrence. In parallel, test low-degree compatible products starting at n=4, unequal powers of compatible pairs, and low-degree products in larger odd ranks. Group exponent vectors by all but one coordinate and retain internal zeros. Return the initial diagonals, monomial diagonals and powers, fixed exponents, and exact failing coefficients: either a_q² < a_{q-1}a_{q+1} or a strict descent followed by a strict ascent."
  }
}
