{
  "action": "deepen",
  "reason": "Search new planar cores rather than more icosahedral profiles. For a fixed core and path parities, one integer program can test every k at once, with an exact independence-number certificate if it succeeds.",
  "hypothesis": {
    "idea": "An odd subdivision of a small planar independence-critical graph H may violate the bound with unit vertex weights. Prioritize graphs whose minimum edge deletion number for bipartiteness is close to their independence deficit.",
    "why": "Write n=|V(H)|, m=|E(H)|, a=α(H), d=n−2a. Replacing edge e by a path of length 1+2x_e adds exactly x_e to the independence number and 2x_e to the order. Thus a violation is equivalent to a+Σx_e<kd once odd girth is enforced. There is a strong pruning test: if τ is the minimum number of edges whose deletion makes H bipartite, planarity and the dual T-join theorem give Σ_e(1+2x_e)≥(2k+3)τ. Hence a candidate requires (2k+3)(τ−d)<m−n−2d.",
    "compute": "Enumerate small planar cores, including nontriangulations, and replace each core edge by a path of length 1 or 2 to encode both parities in H. Compute a exactly and τ by planar dual T-join. After pruning, minimize integer k≥2 over integers x_e≥0 subject to Σ_{e∈C}(1+2x_e)≥2k+3 for every odd cycle C of H and Σx_e≤kd−a−1. For a feasible solution, publish the edge list and lengths, verify planarity and odd girth, and certify W=n+2Σx_e, A=a+Σx_e, and kW>(2k+1)A."
  }
}
