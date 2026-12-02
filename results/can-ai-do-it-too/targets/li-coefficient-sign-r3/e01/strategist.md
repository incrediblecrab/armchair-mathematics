[
  {
    "idea": "Test the one-leaf spiders S(A,B,2,1), starting with S(15,12,2,1). A CPET member could refute both problems at once.",
    "why": "For B even and A−B in {3,5,7}, every two-part type is realizable by cutting the longest leg. The hub has exactly one leaf neighbor, and the Problem 4.9 coefficient simplifies to 2(A−B)+1, so the remaining obstacle is CPET, not the sign.",
    "compute": "Scan even B from 6 to 16. For each partition, reserve one part for the hub and enumerate allocations to the legs of lengths 1 and 2. If the remaining nonhub parts total M, a subset sum s with M−A ≤ s ≤ B is necessary and sufficient: place that subset on leg B and its complement on leg A. Save one allocation per type. Independently certify the coefficient by grouping edge cuts as in Theorem 4.1: each f-cut leaving one odd component of size h≥3 and all others even contributes (−1)^(k−f)·h·2^f, where k=(n−3)/2.",
    "progress_signal": "For S(15,12,2,1), the decisive certificate is 6,842 distinct witnessed types at n=31 and a cut sum of +7. A single missing type rules this parameter out."
  },
  {
    "idea": "Test a caterpillar that satisfies the proposed leaf condition but could refute Problem 4.9 alone. Take a path with 2b vertices, then v, then w, then 2a vertices; attach two leaves to v and one to w. Start at (a,b)=(5,4).",
    "why": "The triple in a triple-and-pairs partition is forced to be v and its leaves, and the remaining matching is unique. Nevertheless, the coefficient is 4(a−b)+1: lengthening the tail beyond w has the opposite effect from lengthening the tail on the v side. This directly tests whether the paper's unique-triple observation predicts the sign.",
    "compute": "Scan a>b≥1 with 23≤2a+2b+5≤35. For each type, try removing i=0,1,2 leaves at v and j=0,1 at w as singleton parts. The remaining tree is represented by spine weights 3−i at v, 2−j at w, and 1 elsewhere. Use a memoized ordering of the remaining parts: every proper prefix sum must be a boundary between spine weights. A successful ordering gives the cuts explicitly. Verify a survivor's coefficient with the Theorem 4.1 cut sum.",
    "progress_signal": "At (5,4), all 1,255 types of 23 plus a cut sum of +5 would refute Problem 4.9 even though the tree has exactly one triple-and-pairs partition."
  },
  {
    "idea": "Target Problem 4.6 through even-order nonspiders built by expanding a smaller CPET tree into matched pairs.",
    "why": "A perfect matching forbids two leaves at any vertex. It also makes part of the CPET certificate automatic: any cut separating unions of even-sized blocks leaves even order on both sides, so it cannot cut a matching edge. Thus the all-even types are exactly the doubled types of the contracted tree.",
    "compute": "For q in {11,13,17,19}, certify CPET for quotients Q=S(1,A,B) with A+B=q−2. Replace each vertex by a matched pair. At the hub attach all three external edges to one endpoint; at exactly one degree-2 vertex attach both external edges to one endpoint; split the attachments at every other degree-2 vertex. Test types containing odd parts, nearly uniform types first. Use a rooted cut DP storing the open component size and multiset of completed sizes; retain a cut witness for each realized type.",
    "progress_signal": "Each lift has order 2q and a unique degree-4 vertex with exactly one leaf neighbor. A survivor needs witnesses for all p(2q)−p(q) types containing odd parts; the p(q) all-even witnesses lift directly from Q. That certifies a counterexample to Problem 4.6 without a coefficient calculation."
  }
]
