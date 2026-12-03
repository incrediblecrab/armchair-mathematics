{
  "action": "extremes",
  "reason": "Target the triangle-rich regime for r=4. If a D-regular graph has at most nD^(2−δ) triangles, sampling at rate p=D^(−1+δ/3) gives o(pn) expected triangles and O(p²nD) expected edges. Deleting one vertex per surviving triangle then yields a large enough sparse triangle-free induced subgraph. The unresolved case is where this uniform sampling fails.",
  "direction": "bound",
  "hypothesis": {
    "idea": "Seek constants ε,c,C>0 such that every K₄-free D-regular graph has, for some D^(−1+ε)≤p≤1, an induced triangle-free subgraph U with |U|≥cpn and average degree at most CpD.",
    "why": "The triangle-free bound on U would give α(G)≥Ω(n log(pD)/D), enough for r=4. Both conditions matter: a large triangle-free neighborhood alone may be too dense.",
    "compute": "First certify the sparse-triangle case using the single sampling potential |U|−triangles(U)−edges(U)/(pD). Then split edges by codegree: in a K₄-free graph each heavy edge has an independent common neighborhood. Test whether sampling these neighborhoods in groups can break heavy-edge triangles while retaining the two required bounds, or find a family obstructing this extraction criterion."
  }
}
