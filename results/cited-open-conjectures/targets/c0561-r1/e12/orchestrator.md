{
  "action": "deepen",
  "reason": "The eight remaining translation-invariant hosts have a small enough gap to target exactly: the best upper bound is 24, while a counterexample needs a section with Δ≥5. No section attaining that threshold has been found.",
  "hypothesis": {
    "idea": "Every one of the eight hosts has Δ<5, or one supplies an explicit section for the exact partner test at (17,7).",
    "why": "The same shattered seven-set orbits must account for the section size under every coordinate-shift order. Enforcing those bounds jointly can exclude a host even when each order separately leaves a positive upper bound.",
    "compute": "Start with pin masks 0x357 and 0x77b, then process the other seven hosts. Use binary member-orbit variables and a flag y_O for each seven-set orbit. For several shift orders π impose |G|≤l_π+Σ_O c_{π,O}y_O jointly, and require 10(|G|−8008)−3Σ_O |O|y_O≥5. Check each candidate by direct traces. If it shatters an eight-set or a seven-set flagged zero, record one selected witness orbit per trace and forbid selecting all those witnesses together unless the seven-set flag is raised. Use exact integer search and retain replayable exclusion certificates. For any surviving section, recompute Δ and seek a partner without assuming it shares the translation symmetry. Report a counterexample only after verifying the assembled family's size, incomparability, and absence of shattered eight-sets."
  }
}
