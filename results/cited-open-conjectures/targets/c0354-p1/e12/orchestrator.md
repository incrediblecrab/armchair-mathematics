{
  "action": "deepen",
  "reason": "Test slack 17, which also catches any slack-16 counterexample by adjoining a free coordinate. Start at (n,p,q)=(25,4,4): the product has size 1,260,872, and deleting one top type costs just one set. An exact trade search can decide whether that loss can be recovered with a strict gain.",
  "hypothesis": {
    "idea": "A winning family may replace several product types at once, with multiple new types sharing the same deletion cost. Search all such trades without limiting the number of replacements.",
    "why": "Fix a maximum product clique P in the trace graph. For any mutually compatible set O of outside types, let D(O) be the types in P conflicting with at least one member of O. The best clique with outside part O has weight exactly B+w(O)−w(D(O)). Thus positive gain is necessary and sufficient, not merely a heuristic.",
    "compute": "Maximize w(O)−w(D(O)) first ignoring conflicts within O: this is a maximum-closure min-cut, with each outside type forcing payment for its conflicting product types. If the bound is zero, prune. If the optimizer contains an incompatible pair, branch by excluding either endpoint; otherwise a positive optimizer gives an explicit witness. After (25,4,4), prioritize near-tied splits. A replay-independent cutoff is q≥1269 for p≤q: traces in layer a+b=8−j have diameter at most 2j+1, so Kleitman's bound gives H_ab≤2L(16,j), and the logged lower-layer ratio is at most Σ_{j=1}^8 2L(16,j)j! binom(9,j+1)/1262^j<1. Use layer pruning before min-cut on the remaining pairs. Retain the certificates; report a win only after checking every self-pair and pair of witness types and recomputing its integer weight against every product split."
  }
}
