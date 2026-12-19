{
  "action": "deepen",
  "reason": "Edge deletion preserves connectivity on a nonbridge and cannot lower radius. Thus in an edge-minimal counterexample, deleting *every* nonbridge must strictly increase R. This gives a local filter before any radius computation.",
  "hypothesis": {
    "idea": "Search deletion-minimal graphs with bridges and at least five independent cycles. A nonbridge whose Randić weight is maximal among its incident edges is deletable: after removal, each endpoint recovers less than half the removed weight. Thus a bridgeless graph cannot be a minimal counterexample.",
    "why": "For a nonbridge with endpoint degrees d,e, the increase in R is at most b(d)+b(e)−1/√(de), where b(d)=(d−2+1/√2)(1/√(d−1)−1/√d): each endpoint has another cycle neighbor of degree at least two. The target uniform bound is 2/9. Four such deletions then cost at most 8/9, less than the spanning-tree margin √2−1/2 supplied by Yang–Lu and D(T)≥2rad(G)−1.",
    "compute": "Verify the 2/9 bound exactly: write d≤e and use b(e)≤1/(2√e). For d=2,…,8 check b(d)+max(0,1/2−1/√d)/√d≤2/9; for d≥9 maximize (x+y)/2−xy on [0,1/3]². Then test larger cores with attached bridges, discarding any graph where a nonbridge deletion has nonpositive exact R change or raises radius. Certify any surviving negative margin by eccentricities and edge-degree multiplicities."
  }
}
