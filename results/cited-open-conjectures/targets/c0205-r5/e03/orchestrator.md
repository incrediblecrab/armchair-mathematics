{
  "action": "team",
  "reason": "Split the first unresolved order, k=3 and n=10, into three exhaustive searches. Fixing the forward arcs up to relabeling preserves completeness; encoding a private cut for each heavy arc targets the obstruction that defeated earlier searches.",
  "hypothesis": {
    "idea": "Test (x,y,q,h)=(4,6,3,9), (5,5,3,8 or 9), and (5,5,4,9) in parallel. The last case is the first in which a heavy arc can have a private cut with both an X vertex in P and a Y vertex in Q.",
    "why": "For such a mixed cut, choose any a in X∩P and b in Y∩Q. Of three internally disjoint a→b paths, at least one avoids the two deleted vertices and must cross the private heavy arc. That path needs two forward arcs; the other paths need one each. Thus q=3 rules out mixed cuts. At q=4 all four forward arcs must be used, so any repeated forward tail must be a, and any repeated forward head must be b.",
    "compute": "For q=3 fix the forward matching; for q=4 enumerate four-edge forward patterns of matching number at least three up to separate relabelings of X and Y. Encode the degree constraints and require every partition P,S,Q with |S|=2 and P,Q nonempty to have a P→Q arc. For each selected heavy arc require a witness partition where it is the sole crossing; light arcs are already critical by degree. Keep checkable UNSAT certificates for exclusions. For a solution, output adjacency lists, independently check strong connectivity after all 56 deletions of at most two vertices, and give a private cut for every arc."
  }
}
