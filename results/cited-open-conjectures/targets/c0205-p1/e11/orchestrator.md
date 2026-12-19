{
  "action": "team",
  "reason": "At k=3, the only order-12 profile with a vertex outside both low-degree classes is (5,6,1), up to reversal. It forces two disjoint A→B arcs and a 12-edge heavy tree. Split the search by the unique indegree-five vertex: it is z, an A-tail of one of the two forward arcs, or an unmatched A vertex.",
  "hypothesis": {
    "idea": "Test whether one completion of a marked heavy tree makes all 12 heavy arcs critical. The other 31 arcs are critical by their endpoint degrees once strong 3-connectivity is established.",
    "why": "Every heavy-arc witness X,S,Y has X disjoint from A or Y disjoint from B. Otherwise N⁺(X∩A) and N⁻(Y∩B) each have size at least three. Apart from forward arcs, S and z contribute at most |S|+1≤3 to their combined size. This requires three distinct forward arcs: none can serve both neighborhoods, since it would cross X→Y. Only two exist.",
    "compute": "In each branch enumerate heavy trees on tail copies B∪{z} and head copies A∪{z}, forbidding z→z. Fix the two forward arcs. Require an unmatched A predecessor and an unmatched B successor of z: deleting both forward tails or both forward heads, respectively, forces these. For each completion of (B∪{z})→B, record the heavy edges witnessed with X disjoint from A; independently do the dual computation for A→(A∪{z}). Pair completions only if their two masks cover the tree. For each surviving pair check all 79 vertex-deletion sets. Report a counterexample only with its arc list, degree table, and a sole-crossing cut for every arc."
  }
}
