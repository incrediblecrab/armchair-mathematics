[
  {
    "idea": "Apply the structural exclusions once and use one exact acceptance test for every remaining family.",
    "why": "The cited Liu bound requires a counterexample to contain an induced C5, excluding all bipartite graphs. Connected chordal graphs have cop number 1, covering trees, split graphs and clique paths. A nontrivial complete join has cop number at most 2, covering connected cographs, complete multipartite graphs and cocktail-party graphs.",
    "compute": "For a fixed graph with longest induced path on L vertices, test only k=max(5,L+1): larger k only weakens the claimed bound. For h=k-3 cops, seed the capture attractor with collisions. Allow passes; add cop states with some marked successor and robber states with every successor marked, to a fixed point. The h cops may move in successive phases provided the robber stays frozen until all h finish.",
    "progress_signal": "A hit requires an explicit connected graph, an exhaustive empty induced-Pk table, and a robber start outside the attractor for EVERY initial cop placement, with cops to move. The unmarked states and legal robber replies certify indefinite evasion. None of the proposals supplies such a hit yet."
  },
  {
    "idea": "Search rotationally coupled Petersen frames first at k=6.",
    "why": "This starts from a P6-free graph needing three cops and has only 4,095 nonempty coupling masks. Taking the interframe mask equal to Petersen adjacency gives a P6-free control, not a counterexample.",
    "compute": "Use n>=2 frames, each a C6 on a_i with b_j adjacent to a_j and a_(j+3), and h adjacent to all three b_j. Between frames choose unordered type pairs invariant under simultaneous rotation of the indices. Enumerate chordless prefixes and game states by vertex types and the equality partition of frame labels. Sequential cop phases make n=min(n,k) exact: a path needs k labels and a transition at most k-1.",
    "progress_signal": "At k=6, test widths 2 through 6; width 6 covers the entire tail. Keep a mask only if it has no induced P6 and defeats three cops. For larger targets stop at k=15: ten stationary cops in one frame block interframe travel, and three more dominate the robber's frame."
  },
  {
    "idea": "Screen affine direction graphs by explicit staircases before solving any games.",
    "why": "This has the cheapest arithmetic rejection test. At k=6 it reduces infinitely many primes to p<=61. Diameter two alone says nothing about induced P6-freeness.",
    "compute": "On F_p^2 use slopes {infinity,0} union {g^j:0<=j<s-2}, with p>=11 prime, g primitive and 4<=s<=1+2 floor(sqrt(p)). Skip k>s+2: one cop per allowed line through the robber can reach that line in one move and cover every reply. Test the staircase (j,aj),(j+1,aj) for each nonzero a. For p>4(k-2)^2 at most (s-2)(k-2)<p-1 multipliers give a chord, so an induced Pk exists. For remaining parameters, exhaust chordless paths from the origin, then solve the game modulo translations.",
    "progress_signal": "A staircase is an explicit rejection witness. Failure to find one is not evidence of Pk-freeness; only an empty exhaustive path table warrants the translation-reduced game computation."
  },
  {
    "idea": "Search clique fibres attached to diagonals of an induced C6, starting with few diagonals.",
    "why": "The cycle anchors guarantee the near-extremal induced P5. Four anchors dominate the graph, so a P6-free template defeating three cops would have cop number exactly 4.",
    "compute": "For each chosen nonconsecutive anchor pair S, add a clique of vertices (S,i), each seeing exactly S among the anchors. Between fibres choose adjacency separately for equal and unequal labels. Enumerate tuples by fibre types and label-equality partitions. For general Ck the exact width cutoff is k, not 2k-5: a path uses k labels and a sequential game transition uses at most k-1. Fold true twins before testing.",
    "progress_signal": "At k=6, widths 1 through 6 suffice, with at most 60 vertices even when all nine diagonals occur. Reject on the first induced P6; for a surviving template retain the three-cop evasion region."
  },
  {
    "idea": "Merge the four-clique intersection-mask searches; try uniform small sets before mixed sizes and folds.",
    "why": "One cop per clique dominates, so the k=6 target is exact: c=4. Independent-twin blow-ups add no candidates because both induced P6 existence and the three-cop verdict agree with the quotient.",
    "compute": "Use vertices (i,A) in four cliques, with cross-edges prescribed by six masks on |A intersect B|. Start with uniform size d=2 or 3, then allow sizes 1 through d. Check connectivity using realizable overlaps. In the mixed-size variant also test cores obtained by folding strictly dominated vertices: folds preserve cop number but can destroy paths. Encode tuples by clique indices and Venn-cell counts. Six sets suffice for P6, five for a sequential game transition and three for neighborhood inclusion, so truncate n at 6d exactly.",
    "progress_signal": "For uniform sets with n>=2d and all masks nonempty, first reject any mask system lacking a private overlap for some ordered pair i,j: three cops can force an exit from i into j while the other two copy the robber's set and cover every such exit. For survivors, report the actual mask and core, not just a failure of this particular strategy."
  },
  {
    "idea": "Prune Kneser graphs by trace masks, testing four disjoint anchors before the more expensive cycle anchors.",
    "why": "Unlike most proposals, the unpruned host already has the desired cop obstruction: KG(N,d) needs d+1 cops for N>d(d+1). The open computational question is whether path-killing deletions preserve evasion.",
    "compute": "First take triples, four disjoint anchor triples on 12 fixed symbols, and keep triples according to their trace on those symbols, including the anchors. The anchors dominate. Alternatively set d=k-3, give each nonedge of Ck a symbol, take each anchor to be its incident symbols, and test the retained component of the first anchor. Record fixed traces and anonymous-symbol Venn counts. With sequential cop moves, truncate the anonymous pool at kd: a path uses k sets and a game transition at most k-1.",
    "progress_signal": "At k=6, 18 anonymous symbols decide the entire larger-pool tail for either anchor system. A surviving mask needs a new three-cop evasion certificate on the retained component; the full-host lower bound does not transfer under deletion."
  },
  {
    "idea": "Test Hamming distance graphs on the quotient only.",
    "why": "Coordinate symmetry makes an exact small-parameter search practical. Replacing words by independent bags of size b>=2 preserves induced Pk existence for k>=4 and changes the cop number only to max(2,c(Q)), so b is not a search dimension.",
    "compute": "On [q]^d, q>=3, join words whose distance lies in nonempty D. Encode a tuple by its histogram of coordinate-wise equality partitions. On k labels, require distinct words and distances in D exactly for consecutive pairs. Generate game moves by extending the histogram with one destination and forgetting the origin. Truncate q at k exactly; for fixed k the histogram count is polynomial in d.",
    "progress_signal": "Retain (d,q,D,k) only when the path constraints are infeasible and every initial cop histogram has an evading robber extension. A positive quotient is already an explicit witness without any blow-up."
  },
  {
    "idea": "Test two Petersen layers with port-dependent joins after the smaller template searches.",
    "why": "Each layer is a sharp P6-free three-cop control, but the port search has up to seven nonempty port patterns per Petersen vertex in each layer. Individual instances are small; the mask space is the cost.",
    "compute": "Replace each Petersen vertex by a clique with ports 0,1,2; across layers join equal nonzero ports completely. Require both nonzero ports in both layers. Keep one vertex per occupied port per clique, since deleted vertices are true twins. This leaves at most 60 vertices. Test k=6, then 7: two stationary cops on ports 1 and 2 in one layer threaten every crossing endpoint in the other, confining the robber while three more cops take a dominating triple in its layer.",
    "progress_signal": "The five-cop strategy eliminates k>=8 without a game search. For k=6 or 7, a positive port pattern must pass both chordless-path enumeration and the unrestricted cop attractor."
  },
  {
    "idea": "Close the six cyclic row/column layers analytically rather than enumerating their masks.",
    "why": "Any optional edge between distinct nonconsecutive layers forces an induced P6. Without such an edge, two cops win regardless of the within-layer masks.",
    "compute": "For optional edge xy in layers i,j, choose partner layers u,v so the only consecutive pairs among the four layers are i-u and j-v: for (i,j)=(0,2) use (5,3), and for (0,3) use (1,4), up to cycle symmetry. Add x' in i, y' in j, and one vertex each in u,v, using four fresh, pairwise distinct rows and columns. Then x',u,x,y,v,y' induces P6: every unintended optional edge has no coordinate agreement. If there is no optional cross-edge, start cops in layers 0 and 3. A safe robber shares a layer with a cop, which stays to prevent exit while the second approaches a neighboring layer.",
    "progress_signal": "This excludes the whole family. The explicit P6 rules out P5- and P6-freeness in the cross-edge case; for k>=7, one cop in each of layers 0,1,3,4 already dominates. No fixed-point search is needed."
  }
]
