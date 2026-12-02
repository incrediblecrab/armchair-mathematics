[
  {
    "idea": "Search the smallest possible order, n=2k+2: test (k,n)=(2,6) for the stated theorem and (3,8) for the open analogue. A k=3 hit would settle the analogue negatively, not refute the k=2 theorem.",
    "why": "The paper’s separate lower bounds force the outdegree-k set X and indegree-k set Y to have at least k+1 vertices each. At this order, avoiding a (k,k) vertex makes X and Y a partition into equal halves. Write q=|A(X,Y)| and h=|A(Y,X)|. Connectivity gives q≥k; degree counting gives h≥q+k+1; the heavy-arc forest gives h≤2k+1. Thus q=k and h=2k+1. The k forward arcs form a matching, since otherwise k−1 endpoints cover them and separate X from Y. The reverse arcs form a spanning tree in the bipartite representation.",
    "compute": "Fix the forward matching by relabeling. Each matched x must omit exactly one internal successor, and each matched y exactly one internal predecessor; all other internal arcs are forced. Enumerate these k^(2k) choices and the degree-compatible reverse trees. Even before degree filtering, k=3 gives only 3^6 × 4^6 = 2,985,984 combinations.",
    "progress_signal": "No hit after exhaustion excludes that entire order. For a hit, output the arc list and degree pairs, forward and reverse reachability trees from one root in every D−S with |S|<k, and for each arc e a pair (S,U) with |S|<k and U a nonempty proper subset of V−S whose only outgoing arc in D−S is e."
  },
  {
    "idea": "Look for a counterexample by changing a perfect matching rather than changing arcs: an edge-minimal bipartite graph may admit a pairing that avoids all low-degree pairs.",
    "why": "In a bipartite graph G with n vertices per side, identify each matched pair and turn every nonmatching edge into an arc from its left pair to its right pair. For a left set U, the resulting external out-neighborhood has size |N_G(U)|−|U|. Thus strong k-connectivity is exactly the matching-independent condition |N_G(U)|≥|U|+k for 1≤|U|≤n−k. A (k,k) vertex occurs exactly when the matching pairs two degree-(k+1) vertices.",
    "compute": "For k=2,3,4 and 2k+2≤n≤14, use seeded edge orders to prune K_{n,n} to edge-minimality under that expansion condition, checking subsets by bitmask. Then forbid low-low edges only in the matching computation and find a maximum matching. If it is perfect, use it to construct D. Every nonmatching edge is already indispensable for expansion, hence its arc is critical.",
    "progress_signal": "Track n minus the matching size. Zero yields an explicit G and matching to expand and certify directly. A positive deficit excludes every pairing of that particular G, not every graph of its order."
  },
  {
    "idea": "Test a directed ring of three identical blocks with exactly three independent arcs across each interface. The block positions can have asymmetric degrees even though the blocks repeat.",
    "why": "Every interface arc comes with its own minimality witness: delete the other two exit vertices of its block, and it is the only arc leaving that block. This lets the search concentrate on making internal arcs critical without creating a (3,3) vertex.",
    "compute": "Use block sizes b=5,6,7. In each block choose three entry ports P and three exit ports Q; wire Q bijectively to P in the next block. Enumerate port overlaps and bijections up to relabeling. Share the b(b−1) internal arc variables across copies. For each selected internal arc representative, encode a partition (U,S,W) with |S|≤2 and that arc the unique U-to-W arc. Forbid (3,3) degrees and add violated connectivity cuts whenever an exact reachability check finds some D−S not strong.",
    "progress_signal": "A satisfying model gives the block arc list and wiring on 15, 18, or 21 vertices; expand it and check the full certificate, including every rotated arc. A proved UNSAT result eliminates all internal arc choices for that wiring; a timeout does not."
  }
]
