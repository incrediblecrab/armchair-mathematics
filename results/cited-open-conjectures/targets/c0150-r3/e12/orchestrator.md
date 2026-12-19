{
  "action": "deepen",
  "reason": "Target four leaves, the first unresolved case. The Laurent coefficient at q=1 of order −(n−2) determines the number of adjacent edge pairs: an adjacent pair contributes 1/3 and a disjoint pair 1/4, after subtracting terms fixed by n. This separates a four-arm spider from a tree with two degree-three vertices, leaving only comparisons within the latter family.",
  "hypothesis": {
    "idea": "The large-root residues distinguish four-leaf trees with two branching vertices. Parameterize each by the arm pairs (a,b)|(c,e) and the distance d between their hubs.",
    "why": "For different pairings of the same four arm lengths, the smaller side sum min(a+b,c+e) differs unless the pairings are isomorphic. Let m be the lesser of the two minima and s=m+1. Trims retaining both hubs cancel. At this first size where a hub can be omitted, the only extra complement is the path P_s consisting of that hub and its two arms. Since n−s>s, the path nonvanishing result separates the pair at a primitive (n−s)-th root.",
    "compute": "Focus on different arm multisets. For omitted size s<n/2, compute the residue by separating retained sets containing both, one, or neither hub. In particular, test cancellation when an arm of length s−1 forbids a path trim at exactly the size where omitting a whole side adds one. Compare the next residue, where trimming one additional leaf on another arm contributes S_Ps·S_P1. Seek an all-order separation; in parallel with that calculation, enumerate all parameter tuples through n=80 by order. For any full modular match, retain both edge lists, check nonisomorphism, and compare D_n S exactly."
  }
}
