{
  "action": "deepen",
  "reason": "The ten remaining masks come from a high-overlap pool, not the full search. Testing all 13-hit masks in 57 terms removes that restriction and covers lengths 55–57 at once.",
  "hypothesis": {
    "idea": "Every 13-hit mask in 57 terms either contains a certified forbidden subset or contains a quartet whose complete list of rational progressions yields at most 12 hits in the full window.",
    "why": "A quartet need not be impossible to exclude a winner. If its genus-one curve has certified rank zero, all rational points can be enumerated, and each nonconstant slope can be scored against all 57 positions.",
    "compute": "Reverse to q>0 and shift the first hit to index 0. Encode exactly 13 selected indices in [0,56], including 0, with no benchmark-overlap condition. Add clauses for verified quartet and sextuple exclusions, including the 19-adic and reciprocal placements. For rank-zero quartets in surviving masks, enumerate all torsion points and map them back to the original square conditions. For each admissible slope, normalize by the square at index 0, clear denominators by a square, and count hits by exact integer square tests. Return any progression with at least 13 hits and its indices. Otherwise block a quartet placement only after its complete list is exhausted; return a checkable unsatisfiability proof or an explicit surviving mask, not a claimed counterexample."
  }
}
