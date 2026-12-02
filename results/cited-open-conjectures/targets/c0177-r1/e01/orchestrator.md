{
  "action": "team",
  "reason": "Start with three distinct ways a colouring could fail: a local Petersen obstruction survives an edit, colourable pieces impose incompatible constraints at a bridge, or the two sparse classes cannot hit all odd cycles.",
  "hypothesis": {
    "idea": "Test (1) rings formed from copies of Petersen minus one edge, joining the degree-two terminals cyclically; (2) pairs of rooted subcubic graphs joined by a bridge, looking for incompatible root constraints; and (3) small cubic graphs with large minimum odd-cycle transversals relative to their packing numbers.",
    "why": "The exact criterion is that disjoint sets C and D, respectively a 2-packing and a 3-packing in the original graph G, leave G−(C∪D) bipartite. The three searches target different reasons this criterion might fail.",
    "compute": "For each candidate, first check simplicity, connectivity, maximum degree, and nonisomorphism to Petersen. Precompute distances in G. Enumerate 3-packings D; for each D, start with C empty and find an odd cycle in G−(C∪D). Branch on adding each cycle vertex at distance greater than 2 from all of C. A bipartite remainder gives a colouring; an odd cycle with no eligible vertex closes the branch. For any failure, return the edge list and an exhaustive certificate recording cycles and branches for every D."
  }
}
