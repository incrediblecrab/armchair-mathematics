{
  "action": "deepen",
  "reason": "At (3,11), a 25-vertex avoider would refute the conjecture. The pentagon reduction makes an exhaustive search possible, and the settled (3,10) case gives an order constraint that seed repair did not use.",
  "hypothesis": {
    "idea": "Search the balanced pentagon blow-up first, then exhaust the maximal triangle-free graphs with one to five exceptional vertices. Search orders of twin classes rather than permutations of labelled vertices.",
    "why": "Let q be the number of exceptions and n_i the five ordinary type sizes, indexed around the red pentagon. Types i and i+2 together form a blue clique, so n_i+n_{i+2}≤10. The five inequalities have total slack 2q; when q=0 they force all five sizes to be 5. There is also a prefix constraint: once a prefix contains a red edge, its suffix must avoid the order-reflected AP₁₀. Otherwise the largest vertex of that path has a blue edge to at least one endpoint of the prefix red edge, extending it to a blue AP₁₁. Since R_ord(MC₃,AP₁₀)=23, ranks 1 and 2 must therefore be blue-adjacent.",
    "compute": "Enumerate exception graphs and multiplicities of ordinary classes (i,S), where S is the exceptional red-neighbour set. Join ordinary classes in red exactly for adjacent pentagon types with disjoint masks. Reject graphs with a red triangle, red degree above 10, fewer than 120 red edges, or a blue clique of size 11. Search the remaining class words using the suffix constraint. For any survivor, output its 300-bit edge mask and independently count red triangles on all 2,300 triples and blue AP₁₁ on all 4,457,400 increasing eleven-tuples; both counts must be zero."
  }
}
