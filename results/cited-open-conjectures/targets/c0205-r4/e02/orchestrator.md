{
  "action": "deepen",
  "reason": "The (k,n)=(3,10) search stopped on a syntax error, not a mathematical obstruction. It is the smallest unresolved case, and the pruning bounds leave only four arc-count profiles.",
  "hypothesis": {
    "idea": "Test whether a 10-vertex counterexample exists using an exact cut-based SAT search. Up to arc reversal, enumerate (p,q,l,h)=(4,6,3,9), (5,5,3,8), (5,5,3,9), and (5,5,4,9). Do not assume the four light arcs form a matching.",
    "why": "The same cuts test both connectivity and minimality. For each two-vertex set S and each ordered nonempty bipartition A,B of V−S, strong 3-connectivity requires an arc from A to B. A heavy arc is critical exactly when it is the sole crossing of at least one such cut; every other arc is critical by degree.",
    "compute": "Encode the degree classes, arc counts, and cut conditions for all four profiles. For any satisfying assignment, output the adjacency list and degree pairs, independently check strong connectivity after all 56 deletions of zero, one, or two vertices, and give (S,A,B) for every heavy arc. If all profiles are UNSAT, retain checkable proofs and report only the exclusion at (3,10), not a conclusion for larger orders."
  }
}
