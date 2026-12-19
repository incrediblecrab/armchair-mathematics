[
  {
    "idea": "Test (k,ℓ)=(3,9) upward on 20 vertices by enumerating dense triangle-free red graphs, not orders of a single circulant.",
    "why": "Every red neighbourhood is a blue clique, so red degrees are at most 8. Seven alternating peeling passes give at most 7·20−28=112 blue edges, hence total red degree deficit Σ(8−d(v))≤4. A red C5 is forced: the red graph cannot be bipartite, and a shortest odd cycle of length g≥7 has degree sum at most 40 (each outsider has at most two neighbours on it), but at least 8g−4.",
    "compute": "Fix a red C5 before choosing the vertex order. Classify the other 15 vertices by their neighbours on it: five possible nonconsecutive pairs, five singletons, or the empty set. Their total shortfall from two attachments equals the degree deficit on the C5, so at most four vertices have exceptional types. Enumerate type multiplicities and triangle-free completions under the degree budget, then search orders modulo permutations of twins. Start with deficit zero, then two and four.",
    "progress_signal": "A 20-vertex ordered mask with zero red triangles on 1,140 triples and zero blue AP9s on 167,960 nine-sets refutes F(3,9)=20. Exhausting a deficit class excludes every graph and order in that class."
  },
  {
    "idea": "Test whether six-vertex pattern counts alone give a downward certificate for (5,6) on 25 vertices.",
    "why": "The missing contradiction is between at most 90 blue edges and the cost of hitting every five-set with a blue edge. Counting pairs of vertices extending the same ordered four-set retains correlations that a degree histogram loses, without fixing a maximal red K4 or an endpoint.",
    "compute": "Use one nonnegative LP variable per allowed ordered six-vertex mask, at most 32,768 variables, normalized to sum to 177,100. For a four-set of fixed ordered type, let X count its 21 outsiders by order gap and four incident colours. For integer a,b, the sum over such roots of (a·X−b)(a·X−b−1) is nonnegative. Expand it exactly in the histogram: each term uses the root and at most two outsiders. Minimize the implied blue edge count, adding violated integer inequalities from the root moment matrices; verify any separating LP dual rationally.",
    "progress_signal": "A checked lower bound strictly above 90 contradicts peeling and proves R_ord(K5,AP6)≤25<26. A bound strictly above 87 would already eliminate the first surviving edge count; a feasible fractional histogram is not a colouring."
  },
  {
    "idea": "Test (6,5) upward by gluing two AP5-free intervals along four shared vertices, looking for incompatible maximum red cliques.",
    "why": "Take consecutive parts L,S,R of sizes 9,4,12 and colour all L–R edges red. Every AP5 contains the edge between its least and greatest vertices, so a blue AP5 must lie entirely in L∪S or S∪R. Unlike a disjoint red join, the two sides must agree on which separator vertices a red clique uses.",
    "compute": "Extract 13- and 16-vertex ordered subgraphs of the reported 19-vertex mask. Match the last four vertices of a left tile to the first four of a right tile by their ordered edge mask. For each red clique T in S, including the empty set, record h_L(T) and h_R(T), the largest private red clique entirely red to T. Group tiles by these profiles. If no pair matches the budget, fix a left profile and use SAT to synthesize a fresh AP5-free 16-vertex right tile with h_R(T)≤5−|T|−h_L(T) for every T.",
    "progress_signal": "A matched pair with max_T(|T|+h_L(T)+h_R(T))≤5 gives a candidate on exactly F(6,5)=25 vertices. Certify the assembled mask directly: zero red K6s on 177,100 six-sets and zero blue AP5s on 53,130 five-sets."
  }
]
