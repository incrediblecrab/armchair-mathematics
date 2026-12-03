[
  {
    "idea": "At k=4, repair four (4,4) vertices of an explicit minimal seed by adding one directed six-cycle, then allowing individual arcs to be deleted without preserving twins.",
    "why": "Use the logged weights (1,1,1,1,1,2,2,3) and row masks (30,37,88,49,74,196,160,27). The change from 31 to 27 deletes each 7→2 arc. Each has four replacements avoiding all three deleted arcs, with interiors (0), (1), (3,5a), and (4,6a,5b), so strong-4 is preserved. Every remaining arc is degree-critical. The only defects are T={2,7a,7b,7c}.",
    "compute": "Choose x→y from the six individual arcs 1→5i, 3→5i, 4→6i. On T together with x,y, try each directed six-cycle consisting of absent arcs: at most 720 trials before symmetry. Including x,y allows an old degree-critical arc outside T to be replaced. In each augmented graph, branch on deletion of currently removable arcs, memoizing masks and pruning as soon as a (4,4) vertex appears; further deletions cannot repair it while preserving strong-4.",
    "progress_signal": "Minimize the number of removable arcs among defect-free states. At zero, emit the expanded row masks, degree pairs, all 299 vertex-deletion checks, and a separating set for each single-arc deletion."
  },
  {
    "idea": "At k=3, use a bidirected Hamiltonian cycle in the icosahedral graph, with each remaining edge oriented singly.",
    "why": "The remaining edges form a cubic graph. Giving every vertex one or two outgoing chords forces degree pair (3,4) or (4,3). Crucially, deleting two nonadjacent cycle vertices leaves two bidirected paths. A heavy chord is critical exactly when it is the sole chord in its direction between those paths for some deletion pair, provided the full digraph is strong-3.",
    "compute": "Enumerate Hamiltonian cycles up to icosahedral symmetry and the 2^18 chord orientations per representative. Reject chord sources and sinks. For each nonadjacent deletion pair, count chords in both directions between the surviving paths: a zero rejects strong-3, and a count of one certifies the named chord. Adjacent deletions and smaller deletions leave a connected bidirected path or cycle. Test cycle arcs separately by direct reachability.",
    "progress_signal": "Look for one orientation in which every heavy chord has a recorded deletion pair; witnesses from different orientations cannot be pooled. The remaining distance to a counterexample is then exactly the number of removable cycle arcs."
  },
  {
    "idea": "At k=3 and n=12, search for a counterexample with a three-vertex feedback set F whose complement is supported on the 3-by-3 product order.",
    "why": "Outside F, an arc may only increase the grid coordinates weakly and at least one strictly. Thus every return path goes through F, without requiring universal hubs or a strong terminal triangle. The grid minimum has exactly three incoming arcs, all from F; dually the maximum sends to all of F. These fix two degree roles before search.",
    "compute": "Use SAT on the 27 possible grid arcs and 60 arcs incident with F. Try six outdegree-three vertices and six disjoint indegree-three vertices, with the opposite degree at least four. For every selected heavy arc require a partition X,S,Y with |S|=2 in which it alone crosses X→Y. Enforce strong-3 by adding a crossing-arc clause whenever a candidate fails one of the 79 deletion checks; split runs by degree-role assignment.",
    "progress_signal": "A satisfying model supplies the adjacency mask and all heavy-arc witnesses simultaneously; degree-critical arcs use the other two neighbors on their low-degree side. Verified UNSAT across all assignments excludes this feedback-set family only, not the general analogue."
  }
]
