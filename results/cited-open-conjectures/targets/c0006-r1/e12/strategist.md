[
  {
    "idea": "At (4,9), the reported 28-vertex near miss may be repairable by recolouring edges incident to at most five vertices.",
    "why": "The packet colouring already has no red MC4 and only 115 blue AP9s. A repair must touch every one of those paths, but it need not preserve packet incidence or give identical vertices identical neighbours.",
    "compute": "Use the logged 28-vertex packet order as the initial colouring. Give each vertex a selector s_i; allow edge ij to change only if s_i or s_j is selected. Require each of the 115 path supports to contain a selected vertex. For budgets 3, 4 and 5, run one 300-second SAT job forbidding every red MC4 and every blue AP9. Keep edges incident to selected vertices free to change in either direction.",
    "progress_signal": "A model refutes the conjecture upward if its edge string independently gives red 0/20,475 and blue 0/6,906,900 on increasing subsets. Checked UNSAT at budget 5 excludes every five-vertex repair of this seed, not arbitrary 28-vertex colourings."
  },
  {
    "idea": "At (3,13), search all orders of a specific 30-vertex triangle-free graph obtained by modifying a pentagon blow-up.",
    "why": "Take independent sets A0,...,A4 of sizes 5,6,6,6,6, with red edges exactly between cyclically consecutive sets. Mark two vertices in each of A3 and A4 and delete the four red edges between the marked pairs. Add x joined in red to all of A1 and all four marked vertices. Everything else is blue. The deleted edges prevent red triangles through x. The graph has 174 red edges against the necessary minimum of 171, and its largest blue clique has size 12. Unlike a pentagon blow-up, x sees three types of an intact pentagon.",
    "compute": "Encode the linear order as a word with the prescribed multiplicities of eight types: split A3 and A4 into marked and unmarked types, and give x its own type. Impose no packet or shuffle order. Use an outside-in reachability DP to forbid blue AP13. For pruning, use the blue 12-clique A1 union A3: its type order has only 924 possibilities, and an outsider can occupy a gap only if the resulting ordered 13-set has a red AP13 edge incident to that outsider.",
    "progress_signal": "A 30-letter word with independently verified longest blue AP at most 12 is an upward counterexample: C=30 and red triangles are absent by construction. A checked UNSAT result rules out every ordering of this host."
  },
  {
    "idea": "Test a downward failure at (5,8): two forced matchings of blue edges may make 31 vertices impossible, one below C=32.",
    "why": "Every 27-subset of a red-MC5-free colouring contains both a blue AP7 and a blue reverse AP7, by the logged (5,7) equality and reversal. Without a blue AP8, the final edge de of a forward traversal a,g,b,f,c,e,d must use d's first blue neighbour to its right. Likewise, the outer edge ag of a reverse traversal must use g's leftmost blue predecessor. Each family of witnessed edges forms a forest: orient each edge from the endpoint that chooses its unique neighbour, always in the same order direction. Neither forest has a vertex cover of size four, since deleting the cover leaves a 27-subset. By König's theorem each therefore contains a five-edge matching.",
    "compute": "On 31 vertices, encode red MC5 avoidance and require five vertex-disjoint terminal edges witnessed by forward AP7s, and separately five vertex-disjoint outer edges witnessed by reverse AP7s, with the first-neighbour conditions above. Do not require disjointness between the two matchings or between their witnessing paths. Start with this relaxation; whenever a model contains a blue AP8, add the clause forbidding that copy.",
    "progress_signal": "A checked UNSAT trace, together with the verified 27-vertex forcing result and the matching deduction, proves R(5,8) ≤ 31 without a level-word restriction. Conversely, a model independently checked to avoid both patterns rules out this downward failure."
  }
]
