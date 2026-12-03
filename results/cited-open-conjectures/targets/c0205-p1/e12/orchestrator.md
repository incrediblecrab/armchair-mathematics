{
  "action": "team",
  "reason": "Assign one search to each remaining order-12 profile with c=0 and q≤4: (a,b,q)=(6,6,3), (6,6,4), and (5,7,4). The sparse forward arcs restrict which cuts can certify a heavy arc, without assuming a particular heavy forest.",
  "hypothesis": {
    "idea": "For a heavy-arc witness (X,S,Y), put U=X∩A and V=Y∩B. If both are nonempty, q=3 is impossible. At q=4, every forward arc must either leave U or enter V, never both. The arcs leaving U have distinct heads; those entering V have distinct tails.",
    "why": "Strong 3-connectivity gives U at least three external out-neighbors and V at least three external in-neighbors. Since the sole X→Y arc goes from B to A, at least 3−|S∩A| distinct forward arcs must leave U and at least 3−|S∩B| must enter V. These groups are disjoint, so together they require at least 6−|S|≥4 arcs. Equality forces the stated distinctness. In particular, a forward A-vertex of degree two must lie in U and a forward B-vertex of degree two must lie in V. Thus the P₄+K₂ forward shape admits no mixed witness: its two degree-two vertices are adjacent.",
    "compute": "Enumerate forward shapes containing a three-matching and filter witness cuts by this rule. For (6,6,3), unless X⊆B and Y⊆A both hold, the pure side has exactly three vertices: high degrees force at least three, and a same-class vertex on the opposite side misses at most three internal neighbors because F is a matching. Require one common arc assignment to satisfy connectivity and certify every heavy arc. For any survivor, output its adjacency masks, verify all 79 vertex-deletion cases, and give a sole-crossing cut for every arc."
  }
}
