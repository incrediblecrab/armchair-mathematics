{
  "action": "extremes",
  "reason": "Target b=10, the first unresolved weighted seed size. The threshold √10 forces a local saturation rule that can prune the search without assuming the truth table is symmetric.",
  "direction": "notP",
  "hypothesis": {
    "idea": "Search for ten disjoint minimal witnesses at zero with weighted sensitivity L<√10, including ordinary sensitivity three as the case t=1.",
    "why": "The costs at the two ends of a sensitive edge are reciprocal, so each exceeds 1/√10. Since 3+1/√10>√10, a vertex with three unit-cost sensitive edges has no others. In particular, every one-bit extension of a minimal triple must retain its color. The same saturation rule applies at zero if there are three singleton witnesses.",
    "compute": "Enumerate all profiles of ten blocks of sizes 1–3 with at most three singletons. First impose the exact common-t constraints on vertices meeting at most three blocks, counting only edges within that domain. An UNSAT certificate there excludes the profile; a SAT assignment is only partial. Expand surviving domains and seek a full truth table with an exact weight certificate before attempting amplification in Lean."
  }
}
