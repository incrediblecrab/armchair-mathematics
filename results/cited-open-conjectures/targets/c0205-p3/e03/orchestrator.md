{
  "action": "team",
  "reason": "Run three unrestricted order-13 searches in parallel, one each for k=3,4,5. This is the first untested order for all three, and a counting bound narrows the search without assuming symmetry or a chamber structure.",
  "hypothesis": {
    "idea": "Search by the partition into outdegree-k vertices O, indegree-k vertices I, and vertices C tight on neither side. In a joint-free candidate these sets are disjoint. At n=13, only |C|=0,1 need testing for k=3, and only |C|=0 for k=4,5.",
    "why": "Write a=|O|, b=|I|, c=|C|, and t for the number of O-to-I arcs. Then t≥k−c: otherwise deleting C and the tails of those arcs separates surviving vertices of O from I. The arc excess |A|−kn is at least max(a,b)+c, so the heavy-arc count |A|−k(a+b)+t is at least max(a,b)+kc+k. The heavy-arc forest bound gives at most n+c−1, hence min(a,b)≥k+1+(k−2)c. Substituting n=13 gives the stated branches.",
    "compute": "Enumerate all feasible (a,b,c) in each branch. Require a sole-crossing cut for every heavy arc simultaneously and impose intact connectivity by adding a cut constraint whenever a deletion set exposes a failure. For any solution, independently verify and output its arc list, all degree pairs, intact strong connectivity for every |S|<k, and an explicit blocker for every arc. Report timeouts separately from UNSAT."
  }
}
