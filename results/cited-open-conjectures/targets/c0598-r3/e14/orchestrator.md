{
  "action": "deepen",
  "reason": "No counterexample is certified. The order-24, maximum-degree-eight branch has a tractable target independent of the residual census: two guards leave only six or seven safe vertices when the second guard has residual degree at least seven.",
  "hypothesis": {
    "idea": "In a 24-vertex P6-free graph of maximum degree eight, three cops suffice if some degree-eight vertex h has a vertex u of internal degree at least seven in R = G − N[h].",
    "why": "With h and u parked, W = R − N_R[u] has 14 − deg_R(u) vertices. At most one component of W can resist one cop, since each such component needs at least four vertices. Also, u has at most one neighbor in N(h), and none if its residual degree is eight. This sharply restricts how the robber can escape when a guard moves.",
    "compute": "Enumerate the P6-free six- and seven-vertex W up to isomorphism, retaining disconnected cases with a resistant component. Test completions allowing either guard to enter that component and pursue jointly with the roaming cop. Use an optional cop edge only when its presence is established; allow every robber exit not excluded. For any surviving explicit graph, exhaust induced P6 extensions and compute the unrestricted three-cop game with passes and coincident cops. If all branches refute, report only the conditional exclusion, not the whole degree-eight case."
  }
}
