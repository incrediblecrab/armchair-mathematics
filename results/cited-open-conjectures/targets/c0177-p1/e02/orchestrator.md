{
  "action": "extremes",
  "reason": "Diameter three keeps the Petersen graph’s strongest constraint: the radius-3 class has at most one vertex. This gives an exact test stronger than comparing packing sizes, and the cubic search is finite: the breadth-first bound is 1+3+6+12=22 vertices.",
  "hypothesis": {
    "idea": "Look for a connected simple cubic graph of diameter at most three, other than Petersen, in which deleting any radius-2 packing leaves odd cycles with no common vertex.",
    "why": "It suffices to test inclusion-maximal radius-2 packings C: enlarging C only deletes more vertices from the residual graph. For each such C, a colouring exists exactly when G−C is bipartite or one vertex meets every odd cycle of G−C.",
    "compute": "Enumerate the cubic candidates by increasing even order through 22. Enumerate maximal C as maximal independent sets of G², using distances in the original graph. For each C, find an odd cycle Q in G−C; if none exists, the graph is colourable. Test deletion of each vertex v of Q, since only those vertices can hit every odd cycle. For a counterexample, save the edge list and, for every maximal C, the cycle Q plus an odd cycle avoiding v for each v in Q. Independently regenerate the maximal packings and check those witnesses."
  }
}
