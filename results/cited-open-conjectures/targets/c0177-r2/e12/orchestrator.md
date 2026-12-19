{
  "action": "deepen",
  "reason": "A lobe can be compatible across a single bridge yet forbid both high colours at its external neighbour. Three copies of such a lobe, one attached to each vertex of a triangle, would give a counterexample: the triangle would have only two independent-set colours available.",
  "hypothesis": {
    "idea": "Search for a subcubic lobe with a degree-two root such that every colouring places a radius-2 vertex within distance 1 of the root and a radius-3 vertex within distance 2.",
    "why": "Adding the bridge increases each distance by exactly one, so these two bounds forbid the respective colours at the triangle vertex. The criterion uses unrestricted lobe colourings and does not assume a bound on either colour class.",
    "compute": "Enumerate one-, two- and three-port blocks through order 12 directly by degree sequence, including roots whose suppression creates parallel edges. Record each rooted lobe's full set of attainable nearest-colour distance vectors, capped at radius plus one. Grow lobes by attaching children at all but one port of a block; check same-colour distances between block and children and between distinct children. Deduplicate identical profile sets, retaining a construction for each. Test every new set for the two bounds and, even if they fail, for exact compatibility of three copies around a triangle. For any failure, output the assembled edge list and certify it independently by residual odd cycles for every eligible radius-3 set and maximal disjoint radius-2 set."
  }
}
