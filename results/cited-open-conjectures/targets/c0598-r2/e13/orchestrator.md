{
  "action": "team",
  "reason": "The last open branch at k=6, n=23 splits into exactly three cases. Choose h of maximum degree d in H and let m count its neighbors in N(g). Since d+m≤7, the possible (d,m) are (7,0), (6,0), and (6,1). Assign one case to each search.",
  "hypothesis": {
    "idea": "Enumerate the common remainder W=G−(N[g]∪N[h]) first, then build both neighborhoods against it. W has only 14−d vertices in every case.",
    "why": "At least one component of W must be nondismantlable: otherwise guards at g and h confine the robber while the third cop wins there. Both neighborhoods obey the same footprint restriction: if a neighbor of either root meets an induced P₄ in W only at one endpoint, the root and that neighbor extend it to an induced P₆.",
    "compute": "Enumerate unlabeled P₆-free W of order seven or eight passing the component test. For each, precompute all footprints passing the P₄ test, including the empty footprint. Extend by the two neighborhoods with overlap exactly m; enforce degree caps and reject induced P₆s as soon as their edges are decided. Test surviving completions with the unrestricted three-cop game. For any robber win, save the adjacency list, an exhaustive induced-P₆ check, and an evasion certificate covering every initial placement and legal cop move, including passes and coincident cops."
  }
}
