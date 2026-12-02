{
  "action": "deepen",
  "reason": "The three-port search tested two lobes joined to each other. It did not test whether a lobe can satisfy three different neighbours simultaneously. A branching network tests that constraint without extending the exhausted two-port ring search.",
  "hypothesis": {
    "idea": "Replace each vertex of a cubic skeleton by a vertex-deleted cubic lobe with three pairwise nonadjacent ports, attaching one port per incident edge. A mixture of lobes may have no globally compatible colouring even though every tested pair is compatible.",
    "why": "Nonadjacent ports make the test exact: a shortest path crossing two seams has length at least four, so it cannot violate any packing radius. It therefore suffices to retain the jointly attainable triples of port profiles for each lobe and enforce compatibility across each skeleton edge.",
    "compute": "Start with K4, the triangular prism and Petersen as skeletons. From the existing lobe pool, retain inclusion-minimal labelled profile tables, allowing all port permutations. Search over table choices at each vertex. Whenever a choice is colourable, block every choice admitting the same local profile triple at every vertex; that witness colours them all. For an incompatible choice, output the explicit expanded graph and independently certify it by giving a surviving odd cycle for every eligible B and every maximal eligible A disjoint from B, using intact-graph distances."
  }
}
