{
  "action": "deepen",
  "reason": "Minimize cycle rank first, then order. Every nonbridge edge e of a minimal violator must satisfy R(G−e)>R(G): deletion cannot lower radius, and the rank screen ensures G−e is not an even path. This gives a local test that rules out whole core profiles before any distance search.",
  "hypothesis": {
    "idea": "Test whether the edge-deletion inequalities are jointly incompatible with F>h in the first unresolved ranks, 81 through 100.",
    "why": "One exact exclusion is immediate: no vertex of total degree two can lie on a cycle. For such a vertex v, choose its smaller-degree neighbor u, put d=deg(u), and let w be the weight of uv. After deleting uv, the gain on v's other edge is at most (√2−1)w. By pendant reduction, u has at most one leaf neighbor, so for d≥3 the gain on its other edges is at most (√(d/(d−1))−1)(d−2+√2)w < (2−√2)w. The gains do not recover the lost w. For d=2 neither endpoint has a leaf neighbor and the total gain is at most 2(√2−1)w<w. Thus every degree-two vertex of the cyclic core lying on a cycle must carry a pendant attachment; there are fewer than 2√Δ such supports.",
    "compute": "Enumerate degree and neighbor-degree profiles, marking bridges and pendant supports. For each nonbridge edge uv of weight w, let S_x be the sum of weights incident to x and a_x=√(d_x/(d_x−1))−1. Require a_u(S_u−w)+a_v(S_v−w)>w simultaneously on every such edge. Combine these exact inequalities with the leaf, rank, and F>h screens, starting at c=81. Realize only surviving profiles and compute all eccentricities; a feasible profile alone is not a counterexample."
  }
}
