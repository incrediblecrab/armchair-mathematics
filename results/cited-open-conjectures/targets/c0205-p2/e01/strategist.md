[
  {
    "idea": "Search the first possible order exactly: k=3, n=8, with k=2, n=6 as a control.",
    "why": "Let X be the outdegree-k vertices and Y the indegree-k vertices. A counterexample needs X and Y disjoint, each of size at least k+1. At n=2k+2 they partition V. Write q=|A(X,Y)| and h=|A(Y,X)|. Connectivity gives q≥k: otherwise deleting one endpoint per crossing arc separates X from Y. Counting indegrees in X gives h≥q+k+1, while the heavy-arc forest gives h≤2k+1. Thus q=k, the X→Y arcs form a matching, the Y→X arcs form a spanning tree in the bipartite representation, and every high semidegree is exactly k+1.",
    "compute": "Fix the matching by relabeling. Start with both parts internally complete. Omit one internal outgoing arc per matched X vertex and one internal incoming arc per matched Y vertex. For k=3 this gives only 729 omission patterns; try the labeled bipartite trees with the required degrees. For each hit emit the arc list, degree pairs, rooted in- and out-trees of D−S for every |S|≤k−1, and for each e=u→v a set S where u cannot reach v in D−e−S.",
    "progress_signal": "Exhaustion without a hit raises the k=3 lower bound to n≥9. A certified k=3 hit refutes the proposed higher-k analogue, not Mader’s k=2 theorem."
  },
  {
    "idea": "Search a directed ring of three eight-vertex blocks whose interblock arcs are critical by construction.",
    "why": "Three disjoint arcs are the only exits from each block. For any one of them, deleting the heads of the other two certifies criticality. This supplies nonlocal witnesses even for arcs whose tail outdegree and head indegree both exceed 3.",
    "compute": "Use four x vertices of (out,in) degree (3,4) and four y vertices of degree (4,3) per block. Repeat one unknown loopless internal adjacency matrix. From each block match {x1,y1,y2} onto {x2,x3,y3} in the next block, cyclically; up to relabeling there are two cases, according as x1 lands on an x or a y. For each case run a 300-second SAT search. For every selected internal y→x require a partition (L,S,R) with |S|≤2 in which it is the sole L→R arc. One witness per rotation orbit suffices. Enforce connectivity by adding a crossing-arc clause whenever a candidate D−S fails a reachability check.",
    "progress_signal": "A model passing every deletion check gives an explicit 24-vertex candidate with no (3,3) vertex. Verify it with the same direct certificate as above. UNSAT for both port cases excludes this ring family; a timeout does not."
  },
  {
    "idea": "Search nonextremal bipartite graphs on 9–11 vertices per side, choosing the perfect matching after determining which edges are dispensable.",
    "why": "Contract matched pairs and turn each nonmatching edge from left endpoint i to right endpoint j into arc i→j. The resulting semidegrees are the endpoint degrees minus one. Thus the matching must avoid degree-(4,4) edges, and it must contain every edge whose deletion preserves 3-extendability. The second paper’s extremal G family has only six high-degree vertices, too few to cover such a matching at these orders.",
    "compute": "Use seeded deletion orders from K(m,m), retaining the Hall inequalities |N(U)|≥|U|+3 for 1≤|U|≤m−3 and the existence of a perfect matching avoiding (4,4) edges. Compute the dispensable set F by bitmasks: an edge ab is indispensable exactly when some tight U contains a and b has no other neighbor in U. At each step find an allowed perfect matching M maximizing |F∩M|.",
    "progress_signal": "|F|−|F∩M| counts exactly the noncritical arcs after contraction. Zero triggers the direct digraph certificate; one identifies a specific surplus arc for the next search move. Positive scores from sampled graphs do not exclude the order."
  }
]
