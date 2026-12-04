{
  "action": "deepen",
  "reason": "Search for a necessary obstruction before spending more runs on clique optimization. Even the proposed five-row target has a toggle bound once a full-row pair is pinned: label rows 1, 3, 4 at position j by v_j, v_{j+2}, v_{j+2}, respectively. The four partial positions then read four consecutive labels. This makes the unpinned cases, not the partial-profile relaxation itself, the remaining issue there.",
  "hypothesis": {
    "idea": "A counterexample must fail a binary basis test: there can be no rank-|B| binary matrix on n columns for which every translate B+t indexes a basis. Search directly for masks that fail this test.",
    "why": "If such a matrix exists, every nonzero row-space word meets every B+t. Two sets in the same row-space coset therefore cannot share a witness, giving the exact star bound of 2^(n−|B|). Duality makes one test cover both B and its complement: complementary columns form a basis in the dual matrix.",
    "compute": "Enumerate affine classes in increasing n through 24 as budget permits, testing the smaller complementary rank. Pin one translated basis to the identity. Try a fast label search first, then exact SAT on misses by requiring a binary inverse for each translated minor. Verify successful matrices by exact rank; distinguish timeouts from proved UNSAT. For the smallest proved obstruction, test B and its complement separately with the witness-count bound and exact weighted-signature clique search. Report a counterexample only with maximal omissions, a covering shift for every pair, and an exact downset count above the star."
  }
}
