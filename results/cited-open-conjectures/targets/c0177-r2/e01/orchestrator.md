{
  "action": "team",
  "reason": "Start with three complementary searches: test whether the Petersen obstruction survives a local modification, whether colourable fragments become incompatible when joined, and whether an obstruction occurs among small graphs with neither feature.",
  "hypothesis": {
    "idea": "Test (1) the Petersen graph with one or more edges subdivided once, (2) cyclic chains of two to six copies of the Petersen graph minus an edge, joining each copy’s second degree-two vertex to the next copy’s first, and (3) connected simple cubic graphs in increasing order through 18 vertices, excluding the Petersen graph.",
    "why": "Subdivision and edge deletion can relax packing constraints. Closing a chain introduces new short paths between fragments, so colourings that work on each fragment need not extend to the chain.",
    "compute": "For each candidate, compute distances in the finished graph. Enumerate every 3-packing D and every inclusion-maximal 2-packing C disjoint from D, testing whether G−(C∪D) is bipartite. This is exact: the two remaining classes are independent sets precisely when the remainder is bipartite, and enlarging C preserves bipartiteness. For any failure, save the edge list and a replayable exhaustive certificate giving an odd cycle in the remainder for every enumerated pair."
  }
}
