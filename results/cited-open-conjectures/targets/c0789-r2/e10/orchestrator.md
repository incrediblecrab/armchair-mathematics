{
  "action": "deepen",
  "reason": "At s=15, the previous A₆ test covered only one group action. A determinant obstruction can screen all 104 transitive groups of degree 15 before any factor enumeration, and the surviving large groups have an exact search with no arbitrary choice of seeds.",
  "hypothesis": {
    "idea": "Test whether a solution on K₁₆ admits a group G of order greater than 105 fixing one vertex ∞ and acting transitively on the other 15.",
    "why": "Each unordered pair {a,b} of the other vertices uniquely indexes the factor whose two neighbors of ∞ are a and b: the rows ∞a and ∞b share exactly one column besides ∞. Thus the quotient rows and columns are isomorphic G-sets, both indexed by one singleton, 15 vertices and 105 pairs. For any subgroup H, let d be its number of orbits on these 121 labels. On the H-fixed subspace perpendicular to the all-ones vector, BBᵀ=14I. The row and column orbit bases have identical Gram matrices, so taking determinants gives det(B_restricted)²=14^(d−1). Hence even d rules out G before signing.",
    "compute": "Screen the transitive degree-15 groups of order >105 for an even orbit count, testing G itself and then subgroups up to conjugacy. For each survivor, take one pair {a,b} per G-orbit. Enumerate permutations p with no 1- or 2-cycles, p(∞)=a and p(b)=∞, for which the pair stabilizer preserves {p,p⁻¹}. Develop each seed under G; reject it unless all distinct factors in its orbit agree exactly once in each relative orientation. Search for one mutually compatible seed orbit per pair orbit. A hit must lift to a binary 242×242 matrix A with row and column sums 16 and AAᵀ=15I+J−P for a fixed-point-free involution P; a negative result excludes only the specified symmetry class."
  }
}
