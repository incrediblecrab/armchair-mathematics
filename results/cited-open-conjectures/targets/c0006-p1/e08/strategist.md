[
  {
    "idea": "At (5,7), shave a clique-Ramsey witness down to a cycle-Ramsey counterexample on C=27 vertices.",
    "why": "Table 15 supplies a 29-vertex colouring with no red K5 and no blue AP7. Deleting two vertices gives 406 choices, all still blue-AP7-free. The question is whether one choice leaves red monotone 5-cycles that can all be broken without creating a blue AP7.",
    "compute": "Take the published 29-vertex witness in its original order. For each deletion pair, mark a red edge as locked if turning it blue would complete an AP7. Reject immediately if any red MC5 consists entirely of locked edges. Otherwise select a surviving red MC5, branch on turning each unlocked cycle edge blue, and update the locks. This branching is exhaustive for red-to-blue repairs because every repair must break the selected cycle.",
    "progress_signal": "Report how many of the 406 deletions survive the initial lock test. A winning leaf gives a 27-vertex red mask: independently check all 80,730 five-subsets for a red increasing path with red closure and all 888,030 seven-subsets in traversal order 1,7,2,6,3,5,4. Zero hits in both proves R≥28; exhausting the leaves excludes only repairs of this witness."
  },
  {
    "idea": "At (3,18), order a specific 43-vertex blow-up of the Mycielski graph of the pentagon. Here C=43.",
    "why": "Use five types of sizes (9,9,8,8,8), with one marked vertex per type. Join consecutive types modulo 5 in red except for marked-to-marked pairs; add an apex red-adjacent exactly to the five marks. This triangle-free graph has independence number 17 and 353 red edges, clearing the required 351. Unlike a pentagon or Wagner blow-up, it contains a 4-chromatic subgraph.",
    "compute": "Start with the type word (02)^8 0, then 4^8, then (13)^8 1. Try independent rotations of the two 17-letter factors. Discard a word if it already has a blue AP18 before marking: marking only adds blue edges among the original vertices. For each of the first few surviving words, exhaust the 9²·8³ choices of marks and 43 apex gaps, or 1,783,296 orders per word. Score each by interval DP on blue outer edges, moving the left endpoint inward, then the right, alternately.",
    "progress_signal": "Record the minimum longest smaller-endpoint-first blue alternating path and the order attaining it. A maximum of 17 is enough: publish the word, five marked positions and apex gap, then independently recompute the path maximum and triangle count. A minimum of 18 or more excludes only the orders tested."
  },
  {
    "idea": "Test a downward failure at (3,14): alternating red pairs at the ends of intervals might already force a blue AP14 on C−1=32 vertices.",
    "why": "In a triangle-free red graph, every vertex outside a red pair has a blue neighbour in that pair. Thus a red pair to the left of a reflected blue AP_t extends it to a standard AP_(t+1); a red pair on the right gives the reflected extension of a standard path. For example, red edges {1,2} and {31,32} are incompatible with avoidance: the middle 28 vertices force AP12, and the two pairs extend it to AP14.",
    "compute": "Build a SAT relaxation on the 496 edge colours with all red-triangle clauses. For every interval track forced blue path lengths in both orientations. Seed them with the smaller Ramsey bounds through t=12 and with the size of each red neighbourhood restricted to the interval, which is a blue clique. Propagate by interval inclusion and by the two red-pair extension rules at every split. Forbid only the standard length 14 on [1,32]. This uses O(14·32²) interval states and fixes no graph template.",
    "progress_signal": "A checked UNSAT trace, with certificates for the smaller Ramsey bounds it uses, proves R≤32<33. If SAT, check the returned colouring by exact path DP: an actual avoider on 32 rules out this downward refutation but does not disprove the conjecture; an AP14 missed by the relaxation identifies the precise limitation of the extension rules."
  }
]
