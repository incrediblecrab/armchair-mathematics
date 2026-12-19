{
  "action": "team",
  "reason": "The bridge search found compatible endpoint colours for every tested lobe. A cut with several edges tests something the bridge search could not: whether one colouring can satisfy all attachments simultaneously.",
  "hypothesis": {
    "idea": "Test three constructions in parallel: rings of edge-deleted cubic graphs joined end to end; pairs of vertex-deleted cubic graphs joined by all six matchings of their three ports; and dot products joining the four ports left by deleting two adjacent vertices in one graph to those left by deleting two independent edges in another.",
    "why": "Start with Petersen fragments. Cutting Petersen can permit colourings while still forcing relations among its ports. A matching can make those relations incompatible, and a ring can fail to close even when each consecutive pair is compatible.",
    "compute": "Seed each search with Petersen, then mix in fragments from cubic bases through order 12. For rings, retain the joint boundary assignments from each fragment colouring, not separate lists of feasible colours at each end. For any apparent obstruction, publish its adjacency list and recompute distances in the assembled graph. Enumerate every 3-packing B, including the empty set, and every maximal 2-packing A disjoint from B; record a residual odd cycle for each pair. Reject the candidate as soon as one residual graph is bipartite."
  }
}
