[
  {
    "idea": "Look for a second compact obstruction among connected simple cubic graphs of diameter at most 3. Enumerate through 16 vertices first, then 18, using Petersen as the excluded control.",
    "why": "Diameter at most 3 allows at most one vertex of the 3-packing colour. Once that vertex is fixed, a single 2-packing must hit every remaining odd cycle.",
    "compute": "For each possible 3-colour vertex z, including the option of leaving that colour unused, enumerate all maximal 2-packings A avoiding z. Measure distances in the original graph, not after deleting z. Test whether deleting A and z leaves a bipartite graph. Maximal packings suffice: enlarging A cannot create an odd cycle in the remainder.",
    "progress_signal": "Count the choices of z that work. Zero on a non-Petersen graph is decisive: save its graph6 string and one residual odd cycle for every enumerated (z,A), so a verifier can regenerate the cases and check each witness."
  },
  {
    "idea": "Look for two individually colourable lobes that cannot be joined by a bridge. Build rooted lobes by subdividing one edge of each connected simple cubic graph on at most 12 vertices, taking the new vertex as root.",
    "why": "A particularly sharp obstruction would be a lobe that forces a 3-colour vertex within distance 1 of its root. Joining two copies at their roots would put two such vertices at distance at most 3.",
    "compute": "For each lobe, tabulate feasible vectors of lower bounds d_c on the root's distance to colour c. For each of the four colours use 0 <= d_c <= s_c, giving just 48 SAT queries per root. Each query uses the ordinary packing clauses and forbids c at vertices closer than d_c. Two lobes can be joined exactly when some pair of feasible vectors satisfies d_c + 1 + d'_c > s_c for every colour: every cross-lobe path uses the bridge.",
    "progress_signal": "An infeasible query with d_3 = 2 and all other bounds zero gives the two-copy obstruction immediately. More generally, any incompatible pair of tables identifies a candidate; save the joined edge list and a checked UNSAT proof for its full distance-based colouring CNF."
  },
  {
    "idea": "Test connected cyclic two- and three-sheeted covers of Petersen, prioritising those that retain the most pentagons.",
    "why": "Unlike a bridge construction, these graphs are bridgeless. A base pentagon whose shifts sum to zero survives as a pentagon on each sheet. Enough overlapping surviving odd cycles could obstruct the colouring even when the 3-packing can use several vertices.",
    "compute": "Use Petersen as the disjointness graph on the 2-subsets of {1,2,3,4,5}. Orient its edges, fix a spanning tree with shift zero, and assign shifts modulo p to the six other edges. An oriented edge uv of shift a joins (u,i) to (v,i+a). For p = 2,3 there are only 791 nonzero assignments in total, all connected. On each lift, ask SAT for disjoint 2- and 3-packings whose union hits every surviving pentagon. Whenever the remainder contains an odd cycle, add a clause requiring the union to hit that cycle too.",
    "progress_signal": "A bipartite remainder gives an explicit colouring, not just a successful pentagon test. UNSAT gives a counterexample certificate consisting of the shift assignment, the accumulated odd cycles, and a checked refutation of their packing-and-hitting clauses."
  }
]
