{
  "action": "deepen",
  "reason": "The evidence favors the conjecture. At n=16 the residual bound is already sufficient; the unresolved case is a mixed family. Start the low-ear peel with a fan, whose meeting pool and two tight ear stars are explicit.",
  "hypothesis": {
    "idea": "The meeting pool of the fan at vertex 0 can be partitioned into 742,900 bins of pairwise chord-disjoint triangulations. Use that certificate to peel the fan orbit, then test the remaining two-ear anchors against successively smaller pools.",
    "why": "A triangulation misses the fan exactly when it contains (15,1). Its meeting pool therefore contains both complete ear stars A at (0,2) and B at (14,0). Each has size 742,900, so every bin must meet each star exactly once. This forces 208,012 bins seeded by A∩B and a perfect disjointness matching between the 534,888 members on each exclusive side. Failure of that matching, unlike failure to extend the bins, would give a counterexample.",
    "compute": "Match A\\B to B\\A first. If matching stalls, test the proposed deficient set X⊆A\\B against the full opposite side, not just sampled edges. If |N(X)|<|X|, output X∪(B\\N(X)) with exact masks and counts: it is intersecting and has size 742,900+|X|−|N(X)|. Otherwise extend the matched and common-star bins to cover the fan pool, allowing rematching. Verify coverage and chord-disjointness before peeling each orbit. Continue with two- then three-ear anchors; once at most 3,439 low-ear triangulations remain, the certified high-ear cap of 739,461 closes n=16."
  }
}
