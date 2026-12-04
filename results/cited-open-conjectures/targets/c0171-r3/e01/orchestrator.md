{
  "action": "extremes",
  "reason": "Let k=n-2 rad. The definitions give 2R=n-S, where S is the sum over edges uv of (1/√d_u-1/√d_v)². A counterexample requires exactly S>k. The k=0 case is settled: every spanning tree must have diameter at least 2 rad-1=n-1, so every spanning tree is a path. Thus the graph is a path or a cycle; the even cycle has S=0.",
  "hypothesis": {
    "idea": "Test the first unresolved cases k=1 and k=2, looking for graphs with enough degree imbalance to make S>k without decreasing the radius.",
    "why": "Every spanning tree contains a path on at least 2 rad=n-k vertices, so it has at most k+2 leaves. In particular, the maximum degree is at most k+2, since all edges at any one vertex can be extended to a spanning tree. These constraints narrow the search without assuming the graph itself is a tree.",
    "compute": "Enumerate small connected graphs under the degree bound and compute radius by BFS from every vertex. For larger orders, vary the lengths of maximal degree-two chains in promising graphs: once a chain has an internal degree-two vertex, further subdivision leaves S unchanged, though the radius must be recomputed. For any strict violation, report an edge list, exact radius, and exact S grouped by endpoint degrees."
  }
}
