{
  "action": "extremes",
  "reason": "The known upper bound for connected P_k-free graphs is k−2, so a counterexample must attain exactly k−2. Start with the smallest k not already settled in the literature; this also makes exact cop-game calculations cheapest.",
  "hypothesis": {
    "idea": "A small graph requiring q cops, or a variant obtained by adding edges, may be P_{q+2}-free. Check the known status of q=3 first; for q=4, start with the 19-vertex Robertson graph.",
    "why": "A known q-cop graph starts on the required side of the game inequality. If it contains an induced P_{q+2}, every P_{q+2}-free supergraph on the same vertices must add a chord to that particular path. This gives a targeted search rather than arbitrary edge edits.",
    "compute": "Set k=q+2. Find an induced k-vertex path by exhaustive path extension. If one exists, branch on its possible chords, deduplicating isomorphic graphs; do not assume edge additions preserve cop number. For each P_k-free candidate, solve the (q−1)-cop game exactly by retrograde analysis with passes allowed. Certify a hit with the edge list, an exact induced-path count of zero, and a robber-winning region covering every initial cop placement."
  }
}
