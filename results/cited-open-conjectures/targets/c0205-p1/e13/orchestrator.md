{
  "action": "deepen",
  "reason": "Test the unrestricted order-12 profile (5,6,1). Its two A→B arcs form a matching, and their pairing can be postponed until the final connectivity check. This removes the involution assumption without requiring a search over all arcs at once.",
  "hypothesis": {
    "idea": "No 12-edge heavy tree H admits a single completion certifying all its edges. For fixed H, split the completion into the blocks (B∪{z})→B and A→(A∪{z}).",
    "why": "Every heavy-edge witness X,S,Y has X⊆B∪{z} or Y⊆A∪{z}. Otherwise X∩A needs three external out-neighbors and Y∩B needs three external in-neighbors. Apart from F=A→B, the first count can use only S∩A and z, the second only S∩B and z. Together these exceptions contribute at most |S|+1≤3, even when z∈S and counts twice. The remaining three contributions require distinct F arcs, but |F|=2. Thus each witness depends on H and just one completion block.",
    "compute": "Enumerate bipartite trees up to isomorphism with seven tail copies, six head copies, and distinguished nonadjacent copies of z. For each H, enforce looplessness and the exact degree constraints in each block, leaving two distinct A tails and two distinct B heads one arc short for F. Require each heavy edge to have a sole-crossing witness in at least one block, using shared arc variables within each block so the witnesses hold simultaneously. For each surviving pair of completions, try both F pairings and check all 79 vertex deletions of size at most two. Return masks, degrees and a deletion witness for every arc of any counterexample; claim exclusion only if every tree is exhausted."
  }
}
