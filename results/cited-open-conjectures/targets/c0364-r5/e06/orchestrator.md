{
  "action": "deepen",
  "reason": "Target rank eight with cuts on partition triples rather than individual hives. One boundary with four unit hives can exclude candidates across many tangent supports and chambers, without relying on the reported rank-seven exhaustion.",
  "hypothesis": {
    "idea": "Every strict-Horn rank-eight boundary whose fiber has dimension at least three, or dimension two with an interior lattice point, dominates a boundary with four unit hives. Test this first with small and padded lower-rank witnesses.",
    "why": "If b−g satisfies the LR-cone inequalities, saturation supplies an integral hive over b−g. Translating four distinct hives over g then gives four over b. Dominance is coordinatewise comparison of the integral Horn and partition-gap slacks, so Dickson's lemma guarantees termination at fixed rank even if the initial witness library is insufficient.",
    "compute": "Fix the zero partition gaps and require strict Horn inequalities. At one relative-interior boundary compute the forced tight rhombi and fiber dimension by exact linear algebra; these are constant on that face. Skip dimensions below two. In dimension two require an integral hive with slack at least one on every nonforced rhombus. Find an uncovered boundary of minimum |ν| and count its unit tableaux, stopping at four. At four, add the boundary dominance cut and reuse it across all gap patterns. At exactly three, retain the partitions, exhaustively certify the unit count, and compute exact dilations until one count differs from both proposed values."
  }
}
