[
  {
    "idea": "Join two punctured copies of the tight 16-vertex graph P to obtain a 29-vertex witness for t=10.",
    "why": "Given P, the equivalence in Proposition 1.4 is valid: copies of P and triangles give every Ramsey lower bound, and heredity makes the upper bounds equivalent to Conjecture 1.1. These searches could refute the identities, not the equivalence. For this search, P minus one vertex and P minus two vertices each still have independence number five. It therefore suffices to prevent two independent five-sets from coexisting.",
    "compute": "Delete one vertex from the first copy and the endpoints of an edge from the second. Enumerate the independent five-sets on each side. Search for cross-edges between the exposed face boundaries: for every pair of five-sets require a cross-edge joining them. Reject nonplanar choices and any choice giving two distinct vertices two common neighbors.",
    "progress_signal": "Skip a patch immediately if a five-set misses its exposed boundary. A hit is an edge list and planar rotation system for which the cross-edges block every pair of five-sets. The same two side tables give exact alpha by maximizing the size of a compatible pair; alpha at most nine refutes the predicted threshold 29."
  },
  {
    "idea": "Search the first open order, 26, for a graph with a degree-three vertex lying on no triangle, outside the paper's triangle-tree analysis.",
    "why": "At t=9 the predicted threshold is exactly 26. A triangulated cylinder gives a small planar search space in which edges can be deleted to destroy four-cycles, while testing exactly whether those deletions create an independent nine-set.",
    "compute": "Use four concentric six-cycles, spokes between corresponding vertices of successive rings, and one cap vertex adjacent to each end ring. Triangulate each of the three belts with uniform or alternating diagonal directions. For each fixed host, use one Boolean per edge. Forbid retaining all edges of every four-cycle, require minimum degree three and a degree-three vertex on no triangle. Whenever a candidate has an independent nine-set S, require retention of at least one host edge inside S.",
    "progress_signal": "A decisive certificate is a retained edge list, its inherited embedding, an independent eight-set, and an exhaustive count of zero independent nine-sets among the 3,124,550 nine-subsets. An unsatisfiable host rules out only that host."
  },
  {
    "idea": "Attach nine triangle branches to the line graph of a 38-vertex fullerene so that their terminal triples block every matching of size 18.",
    "why": "A cubic fullerene R of this order has 57 edges and nine hexagonal faces. In each hexagonal face of L(R), insert a triangle and join its corners to three alternating boundary vertices. The resulting graph has 84 vertices and alpha = 9 + beta, where beta is the largest matching of R containing no chosen triple. Indeed, each fully selected triple costs one branch vertex, and deleting one matching edge per blocked branch removes all such penalties at no greater cost.",
    "compute": "For each small fullerene instance, test all 512 choices of the alternating triples. Enumerate its size-18 matchings by deleting each possible pair of unmatched vertices and listing the perfect matchings of the remainder. For each orientation choice, check whether every listed matching contains a chosen triple. This also excludes size 19, since any legal size-19 matching has a legal size-18 subset.",
    "progress_signal": "If every size-18 matching is blocked and a legal size-17 matching survives, alpha is exactly 26, refuting the predicted threshold 84 for t=27. Save the root edge list, nine triple choices, matching certificate, and common-neighbor counts for the expanded plane graph."
  }
]
