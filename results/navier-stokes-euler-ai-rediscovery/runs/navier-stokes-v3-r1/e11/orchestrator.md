{
  "action": "deepen",
  "direction": "notP",
  "reason": "Test whether the freedom to choose the force reduces the counterexample search to a local unforced singularity. The key is to glue only in a regular annulus, so the force need not inherit any singular behavior from the core.",
  "hypothesis": {
    "idea": "An unforced classical solution on a ball up to time T, with interior velocity blowup but smooth extension of velocity and gauge-normalized pressure through T on a surrounding annulus, suffices for ¬P.",
    "why": "A divergence-free cutoff would give compactly supported smooth initial data. If its momentum residual extends smoothly through T, that residual can serve as the admissible force. This reduces the target without assuming such a singular solution exists.",
    "compute": "Choose a spatial cutoff χ and prove ∇χ·u has zero integral on the annulus at every t<T. Construct an annular divergence correction depending smoothly on time. Show the corrected velocity and cutoff pressure have momentum residual supported in the annulus, then extend that residual through T with compact time support. To exclude every global witness, prove agreement on each [0,s], s<T; no estimate uniform as s approaches T is needed for that step."
  }
}
