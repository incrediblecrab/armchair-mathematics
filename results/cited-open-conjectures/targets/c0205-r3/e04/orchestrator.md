{
  "action": "team",
  "reason": "At k=3, order 13 is the first not excluded by the reported bounds and searches. Its five surviving degree profiles split into three exact searches; together they cover the order up to arc reversal.",
  "hypothesis": {
    "idea": "Test three groups in parallel: (1) (a,b,t)=(4,9,0); (2) (5,8,0) and (6,7,0); (3) (5,7,1) and (6,6,1).",
    "why": "Group 1 has a useful reduction: fix the three-arc A→B matching by relabeling. Each matched A-tail omits exactly one of its three possible internal arcs, leaving only 27 internal A patterns. The heavy tree has 12 edges incident with nine B vertices, so at least six B vertices are leaves whose sole heavy arc must be critical. Group 2 allows extra A→B arcs. In group 3, q=2 for (5,7,1) and q∈{2,3} for (6,6,1); when q=2 the arcs must be disjoint.",
    "compute": "For each profile, solve jointly for the arcs and a sole-crossing cut of separator size at most two for each selected heavy arc. Enforce strong connectivity by adding a cut constraint whenever a candidate fails a deletion test. For a solution, output the labeled arc list and degree pairs, independently check strong connectivity for all 92 deletion sets, and give a sole-crossing witness for every arc. For an exclusion, retain replayable infeasibility proofs and case coverage; report timeouts as unresolved."
  }
}
