{
  "action": "deepen",
  "reason": "Up to reversal, (p,q,ℓ,h)=(7,8,5,13) is the only unresolved profile at (k,n)=(3,15). The five-light matching bound does not cover nonmatchings, and the splice exclusion does not cover the full profile.",
  "hypothesis": {
    "idea": "Test whether any heavy forest in this profile admits one adjacency matrix that realizes all 13 critical-arc witnesses simultaneously. Leave the five light arcs as variables rather than assuming a matching.",
    "why": "Fixing the forest and the exceptional indegree-five head fixes every vertex’s target degrees. Every nonheavy arc already leaves an outdegree-three vertex or enters an indegree-three vertex, so only the 13 heavy arcs need explicit witness variables.",
    "compute": "Regenerate the 5,388 forest types and apply only size filters valid for five lights. For each survivor and each exceptional head up to symmetry, encode the degree constraints and one partition (X,S,Y) per heavy arc, with |S|=2 and that arc the sole X→Y crossing in the common adjacency. Check each resulting graph against all 121 deletions of at most two vertices; on failure, require an arc across the failed cut and solve again. For a survivor, return its adjacency, connectivity certificate, and a deletion witness for every arc. If all instances are excluded, report coverage and only the finite conclusion: no k=3 counterexample on 15 vertices."
  }
}
