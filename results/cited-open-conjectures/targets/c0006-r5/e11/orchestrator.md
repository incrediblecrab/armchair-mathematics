{
  "action": "deepen",
  "reason": "At (7,7), the 33-edge maximum-matching branch admits an exact search with no path profiles or interleavings to enumerate. Its blue six-clique determines the entire minimum cover once the fourth clique vertex is fixed.",
  "hypothesis": {
    "idea": "Search for a 39-vertex avoider with a blue clique Q={q1<…<q6} and this red-arc cover: take the left copy of every non-Q vertex before q4 and the right copy of every non-Q vertex after q4.",
    "why": "A minimum cover of size 33 must represent 33 distinct originals: otherwise at least seven omitted vertices form a blue clique. For any omitted clique Q and any x outside it, consider the unique prescribed AP7 on Q∪{x}. If x<q4, it has rank 1–4, so all its path neighbours lie to its right. At least one incident path edge must be red; since its Q endpoint is omitted, the cover must contain x_L. If x>q4, its rank is 5–7 and the same argument forces x_R. Thus the cut is necessary, not a heuristic.",
    "compute": "Split on q4=c for 4≤c≤37. Select three clique vertices before c and two after it; force Q blue and forbid every red arc not met by the specified cover. Leave all other colours free and impose exact MC7/AP7 avoidance. For a model, export the red edge list and independently count both forbidden patterns over all seven-subsets. If every split is UNSAT, retain checked proofs: this excludes exactly the matching-size-33 branch, leaving matching size at least 34 unresolved."
  }
}
