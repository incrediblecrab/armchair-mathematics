{
  "action": "deepen",
  "reason": "Contracting disjoint pentagons puts Petersen and the tested K6 family at opposite extremes: Petersen has five parallel links between two pentagons, while K6 has one link per pair. Four pentagons give a small exhaustive test of the intermediate regime.",
  "hypothesis": {
    "idea": "Expand each vertex of a connected loopless 5-regular multigraph into a pentagon, assigning its five incident edge ends to distinct pentagon vertices. Search for an obstruction where two or three parallel links couple neighbouring pentagons.",
    "why": "Each pentagon must contain an A or B vertex. Multiple links can both shorten distances between those choices and create additional odd cycles that the choices must hit. The K6 search did not test this combination.",
    "compute": "Exhaust four-vertex skeletons first. Opposite K4 edges have equal multiplicities, so the connected cases up to relabelling are exactly (4,1,0), (3,2,0), (3,1,1), and (2,2,1). With edge ends distinguished, each skeleton needs only 12^4 cyclic-order assignments before symmetry reduction. If all work, test six-vertex skeletons with maximum multiplicity 2 or 3 and no edge cut smaller than four. For any failure, output the expanded graph and enumerate every eligible B and every maximal eligible A disjoint from B, using distances in the intact graph and recording a residual odd cycle for each pair. Do not assume one hit per pentagon."
  }
}
