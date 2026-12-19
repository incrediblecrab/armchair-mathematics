{
  "action": "deepen",
  "reason": "A short path can expose a port obstruction without finding a second tight patch. Its feasibility depends on one exact probability, and the test still works when the independence bound has slack.",
  "hypothesis": {
    "idea": "Some planar patch with nonadjacent degree-two vertices u,v on one face becomes a fractional counterexample after adding a u–v path of length two or three inside that face.",
    "why": "Fix both port marginals at 3/8, which is without loss by thinning, and let x=P(u and v are selected). A length-two path extends the distribution exactly when x≥1/8: its new vertex is available with probability 1/4+x. A length-three path extends it exactly when x≤1/4: its adjacent new vertices each have availability 5/8 and must receive disjoint events of mass 3/8 each; their combined availability is 1−x. Thus max x<1/8 or min x>1/4 certifies which path to add.",
    "compute": "Compute the exact feasible interval of x for every eligible port pair in the five listed patches. Then test patches obtained by deleting an edge uv from simple planar cubic graphs through order 22, retaining triangle-free results and using u,v as ports. Do not filter by independence number; use all independent sets unless tightness forces maximum sets. If the interval is empty, test the patch itself. For any obstruction, output the explicit graph and integer weights w, and verify 8α_w<3w(V) by exact maximum-weight independent-set computation."
  }
}
