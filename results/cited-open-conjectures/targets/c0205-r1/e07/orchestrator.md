{
  "action": "team",
  "reason": "At k=3, n=14, the reported bounds leave three disjoint branches. Testing them in parallel covers the entire order without assuming a construction. A candidate would refute the higher-k analogue, not the quoted k=2 theorem.",
  "hypothesis": {
    "idea": "Split by heavy-arc count h. Up to arc reversal, the possible (x,y,t) profiles are: h=10: (7,7,3); h=11: (7,7,3), (7,7,4), (6,8,3); h=12: (7,7,5).",
    "why": "The h=10 interface is a three-edge matching. At h=12, all high degrees are exactly four, and at most one interface vertex can have degree three or more: two such vertices would either require six edges or cover all five edges, contradicting the required three-edge matching. Thus at most one vertex can supply an exception to the reported saturated-leaf sibling rule.",
    "compute": "In each branch, enumerate interface orbits under independent X and Y relabeling, retaining only interfaces with matching number at least three. Require one common adjacency assignment supporting a sole-crossing-arc cut with a two-vertex separator for every heavy arc; separately feasible cuts do not suffice. For a candidate, output adjacency, degree pairs, forward and reverse reachability for all 106 deletion sets, and a separator witnessing failure after each arc deletion. For an exclusion, retain replayable proofs and orbit sizes checked against labeled interface counts."
  }
}
