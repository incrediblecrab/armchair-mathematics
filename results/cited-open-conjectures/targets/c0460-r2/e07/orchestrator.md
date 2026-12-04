{
  "action": "deepen",
  "reason": "Edge deletion gives a necessary condition at every rank: in a counterexample with the fewest edges, deleting any nonbridge must strictly increase R, since deletion cannot decrease the radius. This can rule out whole corridor types without relying on the unreported rank screens.",
  "hypothesis": {
    "idea": "After the one-tail-per-root reduction, a minimal counterexample has no degree-two vertex on a cycle. More generally, impose the strict deletion inequality on every nonbridge, not just an aggregate bound on endpoint degrees.",
    "why": "Let z have degree two on a cycle, with neighbors u,v of degrees p≤q. Put f(d)=√(d/(d−1))−1. The exact change R(G−uz)−R(G), divided by the old weight of uz, is −1+f(2)√(p/q)+f(p)Σ_{w∈N(u)\\{z}}√(2/d_w). For p=2 the two positive terms total at most 2f(2)<1. For p≥3, u has at most one leaf neighbor, so they total at most f(2)+f(p)(p−2+√2). This is <1 at p=3; for p≥4 it is at most f(2)+1/2+(√2−1)/6<1. Thus deleting uz preserves connectivity, lowers R, and preserves any violation.",
    "compute": "Use the lemma to force every subdivided core corridor with an unmarked degree-two interior to be a bridge. For each remaining cyclic edge uv, require f(d_u)Σ_{w∈N(u)\\{v}}√(d_v/d_w)+f(d_v)Σ_{w∈N(v)\\{u}}√(d_u/d_w)>1. Sum these constraints within each bridgeless component and retain the contributions of incident bridges and tails explicitly. Test the resulting neighbor-degree constraints against the first open profiles at k=257 before enumerating lengths. For any surviving realization, compute all eccentricities and the exact edge-degree sum."
  }
}
