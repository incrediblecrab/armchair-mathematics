{
  "action": "deepen",
  "reason": "At k=7, the four forced robber exits leave only 64 seed masks. Unlike a search over graph families, closing one mask rules out every P₇-free extension of that seed, regardless of order.",
  "hypothesis": {
    "idea": "Every P₇-free extension of the ten-vertex seed loses at least one of its five required robber-winning states.",
    "why": "Write the induced path as a-b-c-d-z-r and start the four cops on K={a,b,c,d}. For each i in K, the cops can shift onto Dᵢ=(K−{i})∪{z}. A winning reply xᵢ must see r and i and avoid N[Dᵢ]. Thus the four exits are distinct, and only the six edges among them are optional.",
    "compute": "First replay the k=6 per-mask counts as a regression check. Then enumerate all 64 k=7 masks, reject induced P₇s, and require (K,r) and all four (Dᵢ,xᵢ). At each node, run robber-state deletion to a fixed point on the current graph, optimistically allowing a fresh reply whenever some P₇-free one-vertex extension permits it. Reject if a required state is deleted. If a move from a required state has no surviving old reply, branch over every admissible fresh-reply mask. Report closed and unresolved masks separately; a stalled branch is not a counterexample. Verify any proposed witness by exhaustive induced-P₇ exclusion and the exact four-cop fixed point without hypothetical fresh replies."
  }
}
