{
  "action": "deepen",
  "reason": "The evidence favors the conjecture but does not prove it: the sharp family approaches the bound from below, and no graph has a strict certificate. The 2,470 unresolved icosahedral skeleton orbits admit a final test that reuses the completed cases.",
  "hypothesis": {
    "idea": "Many residual k=3 profiles inherit a coloring from a certified profile obtained by changing selected labels from 3 to 4.",
    "why": "Label 4 forces terminal overlap zero; label 3 allows overlap from zero to one. Thus any coloring of the strengthened profile extends along the original paths. This works for simultaneous changes, even when a single change alone would violate odd-girth eligibility.",
    "compute": "For each residual orbit, search for eligible profiles not covered by any such certified strengthening, using only strata actually discharged. Price the uncovered profiles with unrestricted rational weights. Report a counterexample only with an explicit planar profile of verified odd girth at least nine, weights of total W, and an exactly computed maximum independent weight A satisfying 3W>7A."
  }
}
