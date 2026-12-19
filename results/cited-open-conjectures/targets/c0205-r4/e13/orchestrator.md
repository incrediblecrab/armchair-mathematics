{
  "action": "synth",
  "reason": "At (k,n)=(3,15), pure shores and shared-end disjointness together exclude all five remaining ℓ=3 profiles without SAT. The four remaining profiles therefore require mixed witnesses, whose light arcs have at most one unit of slack.",
  "hypothesis": {
    "idea": "In any compatible witness assignment, the heavy edges with pure witnesses form a disjoint union of stars. Search the remaining profiles by placing the mixed witnesses first.",
    "why": "A pure X⊆Q has size at least 3: a singleton forces the tail's outdegree to be at most 3, and in a two-vertex X the other vertex has outdegree at most 3. Dually, a pure Y⊆P has size at least 3. At the tail of an X-pure edge, its Y contains all but at most two of P. A second X-pure witness there would have overlapping Y because p>4; a Y-pure witness would need three P vertices disjoint from the first Y. Both are impossible. Thus that tail is a leaf among pure edges; dually, a Y-pure edge has a leaf head. At a star center the disjoint pure shores give degree at most t=floor(max(p,q)/3). For ℓ=3 every witness is pure, so h≤t(15−h). This fails for q=8, h≥11 and for q=9, h≥12.",
    "compute": "Test (p,q,ℓ,h)=(7,8,4,12),(7,8,4,13),(6,9,4,13),(7,8,5,13). For each mixed cut put W=X∩P and Z=Y∩Q. At ℓ=4, the bound 6≤|N⁺(W)|+|N⁻(Z)|≤2+ℓ is tight: every light arc starts in W or ends in Z, never both, with distinct heads for the former and distinct tails for the latter. Thus each nontrivial light component must be a star. At ℓ=5 allow one unit of deficit instead. Enforce the pure-star bound on the other edges, then solve jointly for one adjacency. For any survivor, replay all two-vertex deletions and record a sole-crossing cut for every arc."
  }
}
