{
  "action": "deepen",
  "reason": "A tight 24-vertex core gives a direct test at the first unresolved order, 25. Several attachments can also expose an obstruction that no single attachment detects: they must all extend the same distribution on the core.",
  "hypothesis": {
    "idea": "Add mutually nonadjacent vertices to a tight 24-vertex graph H, each adjacent to two or three degree-two vertices of H. Some planar, triangle-free attachment pattern may force one new vertex to have marginal below 3/8.",
    "why": "Since α(H)=9, any feasible distribution restricts to maximum independent sets of H and gives every core vertex marginal exactly 3/8. A new vertex with neighborhood S can be included precisely when the sampled core set misses S. Because the new vertices are mutually nonadjacent, these availability conditions are jointly sufficient as well as necessary.",
    "compute": "Use the catalogued connected tight 24-vertex cores. Test single neighborhoods first, then families of disjoint neighborhoods that preserve planarity and triangle-freeness. Over distributions on maximum sets with every core marginal exactly 3/8, maximize the minimum of Pr[I misses S] over the chosen neighborhoods. Retain only optima strictly below 3/8. For any hit, output the augmented edge list and integer vertex weights w, and verify 8 max_I w(I) < 3 sum_v w(v) by exact enumeration on the augmented graph."
  }
}
