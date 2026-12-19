[
  {
    "idea": "Search prime-order circulants for a P6-free graph in which no three cops can cover the robber's entire closed neighborhood.",
    "why": "Translation reduces the escape test to one vertex. If every triple avoiding 0 leaves some vertex of N[0] uncovered, the robber has a safe start: translate the test to any unoccupied vertex and choose the uncovered vertex. From a safe position no cop can land on the robber this turn, so the same test supplies a safe reply indefinitely.",
    "compute": "For p = 31, 37, 41, enumerate nonempty step sets S = -S in Z/p excluding 0, up to multiplication by units. Put T = S ∪ {0}. Compute m = min |T − ((a+T) ∪ (b+T) ∪ (c+T))| over nonzero a,b,c, allowing repeats. For m > 0, exhaustively extend induced paths starting at 0 to depth six. The largest run has only 2^20 masks before symmetry reduction.",
    "progress_signal": "A step mask with m > 0 and zero rooted induced P6s is a complete certificate at k = 6. If none survives, that rules out this escape rule at these orders, not history-dependent robber strategies."
  },
  {
    "idea": "Shorten induced paths in the Hoffman–Singleton graph by completing selected neighborhoods, starting with more escape routes than three cops can cover.",
    "why": "In the original graph, girth five and degree seven mean that each cop off the robber's vertex covers at most one of its seven neighbors. Completing the neighborhood of an internal path vertex puts a chord in that path. The question is whether these edits destroy all induced P6s before they destroy three-cop evasion.",
    "compute": "Use vertices A(i,j), B(i,j) modulo 5 and undirected edges A(i,j)A(i,j+1), B(i,j)B(i,j+2), A(i,j)B(h,j+ih) for every h. Choose any union U of the ten fixed-letter, fixed-i fibers. For each of the 1,024 masks, make each original N(u), u in U, a clique. Check the edited graph for induced P6s, including newly created ones, and for dominating triples. Solve the three-cop game on survivors, quotienting by simultaneous translation of the second index.",
    "progress_signal": "Save a surviving mask and its safe-state fixed point: every initial cop multiset must admit a robber start in it, and every legal joint cop move must admit a robber move or pass back into it. Together with the exhaustive P6 check, this certifies a counterexample."
  },
  {
    "idea": "Synthesize an asymmetric graph around an induced hexagon, giving each opposite pair a separate cycle that the pair cannot guard.",
    "why": "A P6-free counterexample must contain a C6: longer holes contain P6, and the quoted long-hole bound otherwise gives three cops. Also, for every pair u,v, some component outside N[u] ∪ N[v] must resist one cop; otherwise two stationary guards and one pursuer win. Such a component contains an induced C4, C5 or C6 because chordal components are cop-win. Trying three disjoint cycles of different lengths is the hypothesis, not a claimed necessity.",
    "compute": "At orders 21 and 24, fix an induced C6 and three disjoint induced cycles of lengths 4, 5, 6, each anticomplete to its assigned opposite pair on the first C6. Leave other edges free. In a 300-second SAT batch per order, require connectivity and no dominating triple; whenever an induced P6 is found, forbid that exact five-edge, ten-nonedge pattern. For each completed model, test every guard pair by dismantling the residual components, then run the exact three-cop game on survivors.",
    "progress_signal": "A model passing every guard-pair test rules out all strategies with two stationary guards, not all three-cop strategies. Count it as a refutation only with its adjacency list, exhaustive P6 exclusion, and a robber-closed state set covering every initial triple. A SAT timeout is inconclusive."
  }
]
