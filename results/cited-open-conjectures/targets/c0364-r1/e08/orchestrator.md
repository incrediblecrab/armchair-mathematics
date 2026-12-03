{
  "action": "synth",
  "reason": "The eight unresolved Weyl orbits can share four-hive certificates. A seed need not have slack one: a seed on a factorizing wall can exclude targets in several orbits and at larger margins.",
  "hypothesis": {
    "idea": "Cover the remaining boundaries by translates of four-hive seeds, using an uncovered boundary to select each new seed rather than guessing generators.",
    "why": "Let S(b) list all dominance and Horn slacks of a normalized, size-balanced boundary b. If S(b) ≥ S(s) componentwise, Horn feasibility and saturation give an integer hive for b−s. Adding it to four distinct hives for s proves c(b) ≥ 4. Dickson's lemma guarantees termination: an infinite sequence of uncovered boundaries would contain an earlier slack vector dominated by a later one.",
    "compute": "Start with the union of the eight η=1 Weyl domains. Request an uncovered boundary b with three distinct integer hives, then enumerate its LR tableaux up to four. If enumeration ends at three, retain the triple and all three tableaux, and certify dimension ≥3 with four affinely independent rational hives. Otherwise minimize the size of a four-hive seed s subject to S(s) ≤ S(b), allowing s outside the search domain. Save its four tableaux and require future targets to violate at least one seed threshold. Retain the final infeasibility proof and reuse the seeds at η=2,…,10."
  }
}
