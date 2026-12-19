{
  "action": "deepen",
  "reason": "At (10,5,40), the two anchors’ neighborhood levels constrain each other. For codegree 12 through 15, their blue neighborhoods also cover all but at most five vertices. This makes the remaining branches worth testing jointly rather than extending one neighborhood at a time.",
  "hypothesis": {
    "idea": "Assign each common neighbor its pair of longest-blue-path levels in the two cyclically ordered anchor neighborhoods. These pairs determine where a mandatory blue matching can lie.",
    "why": "Write X=(u,v) and Y=(v,u) cyclically, and list levels in anchor order (u,v). If both arcs contain common neighbors, the chains x→v→y in N(u) and y→u→x in N(v) force pairs (1,3) on X and (3,1) on Y. If only X is occupied, every common neighbor has first level ≤2 and second level ≥2. Hence every blue edge among them goes from (1,2) to (2,3) in X order. In either case the common blue graph is bipartite; its independence number is ≤9, so König’s theorem forces a matching of size at least c−9.",
    "compute": "Encode both rank systems and the matching simultaneously for interior blue anchors of degree ≥25. Start with the unresolved c=12 through 15 branches, retaining the original linear cut for red paths. Enforce level sizes 7 through 9 and at most 40−25−25+c=c−10 vertices outside the neighborhood union. Leave rank-compatible edges optional. For any full coloring, output its edge masks and independently count (I,R,C); only (0,0,0) on all 40 vertices is a counterexample."
  }
}
