{
  "action": "deepen",
  "reason": "The anchor theorem leaves only anchor-free families at slack 11. Start with (n,p,q)=(15,2,2): no anchor is realizable there, so the search is unrestricted, and 4093 sets would beat every product.",
  "hypothesis": {
    "idea": "Test whether a shifted family can escape all six optimal-form product splits and still exceed the product benchmark. At each rank, escaping a split forces one explicit gate.",
    "why": "For split i, put a=p+2i and leave coordinate a+1 free. A rank-r set belongs to the product iff its prefix counts at a and a+1 are at least p+i and r−5+i, respectively. Those counts differ by at most one. Thus only the first test matters for r≤p+5, and only the second for r≥p+6.",
    "compute": "For the active prefix test (m,T), an outsider has prefix count at most T−1. Put t=min(m,r,T−1). If r−t≤n−m, the gate is [t] together with the first r−t coordinates after m; shifting any outsider forces this gate. Branch on the first outsider rank for each split, pruning with exact weighted conflict-clique covers. Search (15,2,2), (16,2,3), and (17,3,3) for sizes 4093, 5721, and 7541. For a win, emit the type list and independently check every pair, self-pairs, total weight, and all six product sizes. If these cases close, reuse the gates on the remaining parameter rectangles and retain replayable cover charges."
  }
}
