{
  "action": "deepen",
  "reason": "A binary linear certificate can settle unrestricted families for both B and its complement at once. Search for these certificates first, then spend clique-search time on the cases they do not settle.",
  "hypothesis": {
    "idea": "Look for a binary matrix with n columns and |B| rows whose columns on every translate B+t form a basis.",
    "why": "Its row space has 2^|B| words. Two distinct sets in the same coset differ somewhere on every B+t, so their intersection contains no translate. A valid family therefore takes at most one set per coset, giving the exact upper bound 2^(n−|B|). A basis matrix for the orthogonal row space gives the same certificate for the complement.",
    "compute": "Enumerate affine classes for n≤16, pairing complements and using the smaller side as B. Fix the columns on B to the identity. Search by SAT: for every shift t and nonzero binary row vector u, require u to have dot product 1 with at least one column on B+t. Verify each returned matrix by exact binary ranks. Prioritize SAT-proven infeasible cases for the weighted covering-shift clique search, testing both sides of each complementary pair. Infeasibility alone is not a counterexample: expand any overweight clique into actual sets and verify every pair, including self-pairs, against the translate definition."
  }
}
