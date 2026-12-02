{
  "action": "deepen",
  "reason": "A two-vertex extension lemma can remove the subdivision-length cutoff. It reduces arbitrarily decorated paths to three cases per segment: bare, one A, or one B. This makes larger rooted kernels testable without relying on the unreported closure tables.",
  "hypothesis": {
    "idea": "Every rooted block with bridgeless cubic kernel through order 8, or with Petersen kernel, retains M or F under arbitrary A/B subdivisions. Keep the root fixed and shorten each path segment on either side of it independently.",
    "why": "Replacing a bare edge by two consecutive decorated vertices preserves D without increasing either endpoint's load. An A-decorated vertex of sign s contributes zero including its branch. A B-decorated vertex can contribute 2s, or zero if both path neighbors oppose it. For opposite edge ends, alternate along the replacement path and give both new vertices contribution zero. For equal ends of sign s, give the new vertices opposite signs. Put s on an A if one is present: the other vertex then has two opposing neighbors, so both contribute zero. With two Bs, use contributions 2s and −2s. Thus a shortened solution lifts, including a load-zero F witness.",
    "compute": "Enumerate rooted bridgeless cubic multigraph kernels through order 8 and Petersen, splitting the distinguished edge at the root. Up to rooted symmetry, test bare/A/B on every resulting segment by exact signed-imbalance DP; count parallel-edge incidences separately. Report orbit counts and M/F failures. For any failure, expand the actual gadgets and use the full branch table in bridge and hub gluings. Claim a counterexample only for an explicit simple cubic gluing with exact exclusions at both D=0 and D=2."
  }
}
