{
  "action": "deepen",
  "reason": "The control’s weight-1 vertices induce a 68-vertex planar graph H with odd girth at least 13 and α(H)=31. Adding one vertex without increasing α would give χ_f≥69/31>11/5. Deleting the zero-weight vertices preserves the certificate while opening faces for new edges; this changes topology rather than revisiting the excluded path-length edits.",
  "hypothesis": {
    "idea": "Add a vertex v whose neighborhood S meets every maximum independent set of H, while preserving planarity and odd girth at least 13.",
    "why": "Exactly α(H+v)=max(31,1+α(H−S)), so hitting every independent 31-set is necessary and sufficient. No new short odd cycle appears precisely when no two vertices of S are joined in H by an odd path of length at most 9.",
    "compute": "Reconstruct H from the stated support. Search for S with Boolean variables: forbid pairs at odd distance at most 9, and whenever H−S contains an independent 31-set, require S to meet it. Test planarity of H+v without fixing an embedding; for a nonplanar candidate, forbid the simultaneous spokes in a Kuratowski witness. If this search is infeasible, allow chords among old vertices too: require an added edge inside each surviving independent 32-set on the 69 vertices, and forbid each detected short odd cycle or Kuratowski subgraph. For a hit, output the edge list, planar embedding, exact odd-girth check and exact independence-number certificate with unit weights."
  }
}
