{
  "action": "team",
  "reason": "The k=1 case follows from Grötzsch’s theorem. Start at odd girth 7, but test larger odd girths too: for a graph of odd girth g, the strongest applicable bound is at k=(g-3)/2.",
  "hypothesis": {
    "idea": "Test three families in parallel: small plane graphs with every face of length 7 or 9; nonuniform subdivisions of K4, wheels and prisms; and graphs formed by gluing odd-cycle patches along a shared path rather than just an edge.",
    "why": "The first family packs shortest odd cycles together. The second allows larger odd girths on small underlying graphs. The third tests whether two planar patches impose incompatible coloring constraints on their shared vertices. In all three, nonuniform vertex weights may detect a failure that the ratio |V|/α(G) misses.",
    "compute": "For each candidate, verify planarity and compute odd girth g as the minimum distance from (v,0) to (v,1) in the parity double cover. For finite g≥7 set k=(g-3)/2. Search the fractional-coloring dual for nonnegative weights, then scale a promising rational witness to integers w. Output an edge list, a planar embedding, and an exact computation of M=max{w(I): I independent}. Accept only if k·Σw>(2k+1)·M: each color class is independent, so every (a:b)-coloring satisfies b·Σw≤a·M."
  }
}
