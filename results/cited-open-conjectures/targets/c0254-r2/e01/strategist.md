[
  {
    "idea": "A cubic graph with three unequal branches joined by bridges to one vertex could force an imbalance of at least four.",
    "why": "At most one branch root can match the hub's color, and that root must have no same-colored neighbor inside its branch. Thus three branches that each admit imbalance one in isolation need not admit compatible colorings whose imbalances cancel.",
    "compute": "Subdivide one edge in each connected simple bridgeless cubic graph on at most 10 vertices, trying every edge orbit. Use the subdivision vertex as a port. Enumerate the exact table (port color, number of same-colored port neighbors, D), where D = |B|−|W| and every vertex has at most one same-colored neighbor. For two rounds, join pairs of branches to a new degree-two port, checking the added edges and summing imbalances including the new vertex. Keep one construction per distinct full table. Finally join triples to a cubic hub.",
    "progress_signal": "A hub table missing 0 but containing −2 or 2 is only a failure of exact bisection. A table missing all three, together with the branch constructions and their tables, certifies a counterexample."
  },
  {
    "idea": "Test three interleaved odd leaf circuits, the first case not covered by the paper's bound of two for a specified tree decomposition.",
    "why": "Each odd circuit forces a monochromatic edge. The question is whether the tree prevents those defects from being accommodated at near balance, not whether the paper's particular precoloring fails. A different tree decomposition could still certify the graph positively.",
    "compute": "Join a hub to the roots of three binary trees with seven leaves each, recursively splitting m leaves into floor(m/2) and ceil(m/2). Number each arm's leaves 0–6 from left to right and form a 7-cycle in steps of 3 modulo 7. In the cycle lists only, swap one entry of list A with one of B, then one of B with one of C. This gives at most 7^4 candidates on 40 vertices. For each bridgeless candidate, impose not-all-equal(x_u,x_v,x_w) for every vertex v and every pair of distinct neighbors u,w, with 19 ≤ Σx_v ≤ 21.",
    "progress_signal": "The four swap positions and a checked UNSAT proof for that unrestricted formula certify a counterexample. If every candidate instead yields a coloring, the entire swap family is ruled out."
  },
  {
    "idea": "An odd cyclic cover of the Petersen graph could amplify its unavoidable imbalance of two.",
    "why": "In a p-sheet cover, any admissible coloring constant on fibers has absolute imbalance at least 2p. The decisive test is whether a coloring that varies between sheets can restore balance. Preserving the Petersen pentagons makes that test small and exact.",
    "compute": "For p = 5,7, use edges u(i,t)u(i+1,t), v(i,t)v(i+2,t), and u(i,t)v(i,t+a_i), with indices modulo 5 and p respectively. Set a_0 = 0 and normalize the first nonzero shift to 1; this leaves 156 and 400 connected candidates. Each pentagon has exactly ten legal states: choose its unique monochromatic edge and that edge's color. Across a spoke, equal endpoint colors are allowed only if neither endpoint touches its pentagon's monochromatic edge.",
    "progress_signal": "Each pentagon contributes +1 or −1 according to its majority color. For a specified (p,a), a checked zero count of compatible assignments with total −2, 0, or 2 certifies a counterexample. The count must allow independent states on every pentagon, not just sheet-invariant states."
  }
]
