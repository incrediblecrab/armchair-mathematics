{
  "action": "deepen",
  "reason": "At order 23, a minimum counterexample cannot have the additional exterior components that the unfinished search allowed. This fixes the residual order at each maximum degree and gives a pruning test at every vertex, not just the chosen guard.",
  "hypothesis": {
    "idea": "In a minimum-order P6-free counterexample, every component U of G−N[h], for every vertex h, must resist two roamers with h parked. In particular, c(U)≥3.",
    "why": "Delete U and project every vertex of U to h, fixing all other vertices. Every exit from U lies in N(h), so robber moves project to legal moves or passes. G−U is connected and P6-free, hence three cops win there by minimality. Follow that strategy until projected capture. If actual capture has not occurred, a cop is at h and the robber is in U. Parking that cop blocks every exit while the other two reposition. Thus even one component that two roamers can clear contradicts minimality, regardless of the other components.",
    "compute": "Use the ten-vertex lower bound for a three-cop graph. At order 23, Δ≥3 since paths and cycles need at most two cops. For a maximum-degree v, G−N[v] is nonempty and has 22−Δ≤19 vertices, so it must be a single component R. Enumerate only residuals with |R|=22−Δ and exterior exactly {v}∪N(v). Apply the same component test at every vertex: reject any forced isolated antineighborhood component of order below ten, or any component provably clearable by two roamers. On partial graphs require separation even under possible edges and use forced cop moves for clearance. Record residual-by-degree counts and run exact induced-path and unrestricted three-cop checks on survivors."
  }
}
