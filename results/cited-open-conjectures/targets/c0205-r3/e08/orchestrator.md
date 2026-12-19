{
  "action": "synth",
  "reason": "Combine the sparse A→B count with the heavy-arc witness cuts. This gives a new restriction on seven of the eleven order-14 profiles and a quantitative filter for the other four. The target is the k=3 analogue, not the proved k=2 statement.",
  "hypothesis": {
    "idea": "When q+t=k, every heavy-arc witness (U,S,W) satisfies U∩A=∅ or W∩B=∅. In particular, for t=0 one witness shore lies entirely in B or entirely in A.",
    "why": "Suppose X=U∩A and Y=W∩B are both nonempty. No arc goes from X to Y: the sole U→W arc is heavy, so its tail is not in A and its head is not in B. Hence |N⁺(X)| and |N⁻(Y)| are each at least k, since deleting either neighborhood otherwise separates X from Y. Let p count distinct B-heads of arcs from X, and r distinct A-tails of arcs into Y. The two arc sets are disjoint, so p+r≤q. In the neighborhood sum, vertices of S outside the high-both class contribute at most once; high-both vertices contribute at most once unless in S. Thus 2k≤|N⁺(X)|+|N⁻(Y)|≤|S|+t+p+r, forcing p+r≥k+1−t. This contradicts q+t=k.",
    "compute": "Enumerate the sparse A→B placements up to symmetry before assigning witnesses. In the seven q+t=3 profiles, discard every mixed witness. In the remaining four, retain a mixed witness only if its actual distinct-head and distinct-tail counts satisfy p+r≥4−t; when q+t=4, every A→B arc must contribute without duplication. Combine the reduced domains with common-endpoint shore disjointness and exact degree constraints. For any survivor, output its adjacency rows, check every deletion of at most two vertices, and give a sole-crossing cut for every arc. Record incomplete searches separately from exclusions."
  }
}
