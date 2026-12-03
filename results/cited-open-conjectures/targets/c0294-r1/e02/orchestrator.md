{
  "action": "deepen",
  "reason": "The triangle-reversal family obstructed paths at one anchor pair but still had 2-balanced cycles elsewhere. At (c,r,k) = (5,4,2), test the necessary obstruction at every anchor pair simultaneously, without restricting how edges between classes are oriented.",
  "hypothesis": {
    "idea": "There may be an 8-regular orientation of K_{4,4,4,4,4} with no 2-balanced cycle. In such an orientation, for any two vertices a,b in one class, every a-to-b path visiting each other class exactly once must intersect every such b-to-a path internally.",
    "why": "Two internally disjoint paths of these opposite directions concatenate to a simple 2-balanced cycle. This gives a compact initial SAT constraint without assuming that every 2-balanced cycle splits this way.",
    "compute": "Use 160 edge bits and require outdegree 8 at each vertex. For each ordered anchor pair (a,b) and transversal T of the other four classes, make each of the 24 directed path orders through T imply P(a,b,T). For disjoint T,U, forbid P(a,b,T) and P(b,a,U) from both holding. For each surviving orientation, count directed Hamilton cycles on all 6^5 = 7,776 selections of two vertices per class by exact subset DP. If a cycle exists, add a clause requiring at least one of its ten arcs to reverse and continue. If the total is zero, publish the adjacency bits, degree vector, and independently recomputed zero count. UNSAT rules out only this parameter triple; a timeout is inconclusive."
  }
}
