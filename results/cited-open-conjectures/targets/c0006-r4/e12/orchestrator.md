{
  "action": "deepen",
  "reason": "At (8,5), the verified upper bound is 30. An exhaustive exclusion on 29 vertices would therefore refute the conjecture downward; an avoiding colouring would establish equality. The band colouring gives a complete eight-branch split without fixing any edges outside one cycle.",
  "hypothesis": {
    "idea": "Test whether every colouring on 29 vertices contains a red MC₈ or a blue AP₅.",
    "why": "On vertices 1,5,9,13,17,21,25,29, at least one of the eight cycle edges must be blue in any avoiding colouring. Branch on the first such edge in traversal order, including the closing edge (1,29). This partitions all candidates, not just repairs of the band colouring.",
    "compute": "Adapt the (8,5,30) encoding to 29 vertices. Forbid a red increasing seven-vertex path from i to h whenever some j>h has both ij and hj red. For AP₅, forbid a row b from having blue edges bd,be with b<d<e where d has a blue left neighbour c>b and e has a blue left neighbour a<b: these are exactly the traversal edges of a,e,b,d,c. Check an UNSAT proof for every branch before claiming R≤29. If any branch is SAT, export its edge mask and independently count forbidden copies over all increasing 8- and 5-tuples."
  }
}
