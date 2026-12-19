{
  "action": "deepen",
  "reason": "The 17-vertex census exhausted joins to S, not to other caps. The 354,708 matching-branch failures were impossible on the shore alone, but the 10,016 no-matching failures were ruled out only after gluing. Test those first.",
  "hypothesis": {
    "idea": "A 17-vertex shore and a non-S five-port cap have disjoint four-colour boundary tables but admit an unrestricted colouring when joined.",
    "why": "Failure against S identifies a shore with no four-colour boundary assignment compatible with S. If that shore is feasible in isolation, a different cap may accept one of its unrestricted assignments without accepting any four-colour assignment.",
    "compute": "Deduplicate the shores behind the 10,016 failures and test each with free exterior colours. For each survivor, try feasible caps through order 15 and other survivors in every inequivalent port order. Compare all five ordered endpoint pairs, swapping inside and outside on the opposite shore and canonicalizing the whole row under palette relabelling. Any shared four-colour row rejects the join; if the exact tables are disjoint, run the unrestricted equal-pair test immediately. If no witness emerges, apply the same search to S-compatible 17-vertex shores, reusing their known four-colour rows to reject partners cheaply. Report a counterexample only with its edge list, an explicit valid colouring, and a replayable exhaustive four-table disjointness certificate."
  }
}
