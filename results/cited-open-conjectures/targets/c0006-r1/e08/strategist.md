[
  {
    "idea": "Upward at (3,13): reorder a 30-vertex triangle-free graph with chromatic number four, rather than a blow-up of a red 5-cycle.",
    "why": "Use classes A_i of size 3 and B_i of size 2 for i modulo 5, plus a class Z of size 5. Make exactly A_i–A_{i+1}, B_i–A_{i±1}, and Z–B_i red, with all edges inside classes blue. This weighted Mycielski graph is triangle-free in every order. Its largest blue clique has size 11: with Z it uses at most two A classes and no B; without Z the maximum is 10. Thus the blue-clique obstruction from the log does not settle it.",
    "compute": "Enumerate the 30,240 orders of the ten A and B blocks that preserve A_0,…,A_4. Insert packets of two and three Z vertices independently into the eleven gaps, allowing coincidence: 3,659,040 orders. For each, compute the longest blue alternating path by interval DP. On a blue outer edge i<j, alternate between moving i strictly inward and moving j strictly inward; start by moving i, as required by the paper's traversal. Row and column maxima give O(30²) time per order.",
    "progress_signal": "An order with maximum at most 12 gives an explicit avoider at C=30; publish its class word and exact DP maximum. A minimum of at least 13 excludes precisely these orders, not the underlying graph in every order."
  },
  {
    "idea": "Upward at (5,7): use three consecutive intervals of red monotone path height two, instead of five consecutive blue cliques.",
    "why": "Within each interval, red sources and sinks can interleave; the interior need not be copied from any known witness. A red MC_5 must use all three intervals with occupancies 2,2,1 in some order. This leaves freedom to block cycles by choosing which internal red pairs can connect across intervals.",
    "compute": "At C=27 try interval sizes (9,9,9), (8,10,9), and (10,8,9), one SAT run each. Give every vertex a source/sink bit; permit an internal red edge i<j only from a source to a sink. This is exactly the no-increasing-red-triple condition. Leave cross edges free. Forbid red perimeter edges on each 2,2,1 tuple (34,992 tuples in the balanced case), and forbid blue AP_7 by interval DP or by adding clauses for actual blue paths.",
    "progress_signal": "For a model, publish the 351 edge bits and independently check all 80,730 five-tuples and 888,030 seven-tuples for zero forbidden copies. Checked UNSAT excludes only the specified interval sizes and height restriction."
  },
  {
    "idea": "Downward at (6,6): test whether the red 5-cycles forced on 27 vertices are incompatible with avoiding both a red 6-cycle and a blue AP_6.",
    "why": "The checked R_ord(MC_5,AP_6)=23 gives a two-case argument. In a blue-AP_6-free colouring choose a red 5-cycle Q in the first 23 vertices. Either another red 5-cycle misses Q, or, for every v in Q, deleting Q minus {v} leaves 23 vertices and forces a red 5-cycle meeting Q exactly at v. Every such cycle also forces blue edges: an outside vertex cannot have red edges to both cycle vertices bracketing it in cyclic order, since inserting it would give a red MC_6.",
    "compute": "Run two SAT instances at N=27 with all edge colours free and both original forbidden patterns enforced. In one, select Q and a disjoint red 5-cycle; in the other, select Q and five red 5-cycles with the stated singleton intersections. Use existential vertex positions, not fixed placements, and add the bracketing blue disjunctions for each selected cycle, including the wraparound gap.",
    "progress_signal": "Checked UNSAT proofs for both branches, together with the 23-vertex result and the case split, certify R_ord(MC_6,AP_6) ≤ 27 < C=28. A verified 27-vertex model instead rules out downward failure at this pair; it is not itself a counterexample."
  }
]
