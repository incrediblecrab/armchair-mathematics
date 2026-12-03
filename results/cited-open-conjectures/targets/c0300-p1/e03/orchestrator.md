{
  "action": "deepen",
  "reason": "The missed-edge search reduces to adding one cubic vertex to a tight graph. If every maximum set misses adjacent cubic vertices u,v, it must contain both other neighbors of u: otherwise a single swap puts u in a maximum set. Deleting any such forced neighbor x lowers α by one and the slack 8α−3n by five. Since the slack stays nonnegative, the proposed slack-four case is impossible, and the slack-five case leaves a tight core H.",
  "hypothesis": {
    "idea": "A tight core H admits a new vertex x attached to three neighbors S so that every maximum set of H−S misses a vertex v adjacent to u∈S. Then doubling the weights of u and v can give an exact violation by one.",
    "why": "Write a=α(H)=3|V(H)|/8. The required tests are α(H−S)=a and α(H−(S∪N_H[v]))≤a−2, with v outside S. The second test and the unweighted theorem force |S∪N_H[v]|≥6. Since u belongs to the intersection and degrees are at most three, equality is necessary: |S|=3, deg_H(v)=3, and S∩N_H[v]={u}.",
    "compute": "Prioritize tight cores on 24 and 32 vertices. Enumerate independent triples S of vertices of degree at most two, retaining those for which adding x adjacent to S preserves planarity. For each eligible v, run the two exact independence tests. On a hit, output the edge list and verify the integer weights directly: every maximum set contains x and misses u,v, so doubling adjacent u,v gives A=a+1, W=|V(H)|+3, and 3W−8A=1. If there is no hit, report the core families actually covered."
  }
}
