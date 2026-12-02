[
  {
    "idea": "Look for a diameter-three cubic graph in which no 2-packing leaves a graph repairable by one vertex deletion.",
    "why": "Diameter three forces the 3-packing D to have size at most one. It suffices to test inclusion-maximal 2-packings C: enlarging C only deletes more vertices, and if it absorbs the sole vertex of D, that vertex is no longer needed.",
    "compute": "Generate connected simple cubic graphs of orders 16 and 18, filter for diameter three, then shard order 20 if time permits. Enumerate maximal independent sets of G². For each such C, find an odd cycle Z in G−C; if none exists, the graph is colourable. Otherwise only vertices z of Z can repair G−C, so test bipartiteness of G−C−z for each z.",
    "progress_signal": "Count graphs where D cannot be empty and only one vertex can serve as D. A hit has a direct certificate: output graph6 and, for every maximal C, the cycle Z and an odd cycle avoiding each z in Z. A checker can regenerate the maximal sets and verify every cycle."
  },
  {
    "idea": "Make two overlapping four-edge splices of Petersen graphs so that repairing the second splice constrains both sides of the first.",
    "why": "A four-port interface can impose joint colour constraints invisible at any single port. Cutting one of the first splice edges during the second splice prevents treating the first repair as a finished, independent block.",
    "compute": "Use the log's outer/inner Petersen labelling. Cut spokes a0b0 and a1b1 in one copy; delete adjacent vertices a0,b0 from another. Join the four exposed vertices on each side by each of the 24 bijections. In each resulting graph cut one joining edge and one vertex-disjoint nonjoining edge, then attach a fresh Petersen minus a0,b0 by each bijection. This gives at most 52,992 labelled trials of order 26 before deduplication; preserve the marked join when deduplicating the first stage. Test connected outputs by exact four-colour SAT using BFS distances in the assembled graph.",
    "progress_signal": "For colourable finalists, enumerate the feasible colour tuples on the four ports of the last copy, modulo exchanging the two low colours. A single tuple indicates a forced repair; zero tuples count as a hit only with the explicit graph and a checked refutation of its unpinned distance CNF."
  },
  {
    "idea": "Search fullerenes where separated clusters of an odd number of pentagons compete for the same high-colour vertices.",
    "why": "Hitting every pentagon is not enough. For U=C∪D, bipartiteness of G−U is equivalent to being able to mark primal edges incident with U so that each pentagon has odd mark parity and each hexagon even parity. Indeed, mark monochromatic edges of an extended binary labelling; conversely, the face parities make flipping labels across unmarked edges consistent on every cycle. Thus the marked dual edges must connect odd defects, not merely touch them.",
    "compute": "Generate fullerene duals with buckygen for primal orders 40 through 52. Encode disjoint C,D with their original-graph distance exclusions, one mark bit per edge allowed only at an endpoint in U, and the face parity equations. Prioritize graphs with the largest minimum dual pairing distance sum among their twelve pentagons.",
    "progress_signal": "Compare the minimum |D| needed merely to hit all pentagons with the minimum needed to satisfy face parity. A strict gap isolates the proposed global obstruction. For unrestricted UNSAT, export the primal graph6 and independently produce and check a refutation of the ordinary four-colour distance CNF; all-SAT settles only the enumerated orders."
  }
]
