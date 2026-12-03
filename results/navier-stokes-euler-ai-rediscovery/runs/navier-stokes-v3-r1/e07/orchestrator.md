{
  "action": "deepen",
  "direction": "bound",
  "reason": "One shell at the detected threshold costs only summable energy. A stronger test is whether breakdown requires unbounded total critical shell mass along every late sequence, rather than one threshold shell at a time.",
  "hypothesis": {
    "idea": "If the smooth branch breaks at finite T, then for every fixed R > 0 the sum of (√λ ‖P_(λ,2λ]v(t)‖₂)³ over dyadic λ ≥ R tends to infinity as t approaches T.",
    "why": "The refined Sobolev embedding bounds ‖v‖₃ by the ℓ³ norm of these shell amplitudes. The L² energy bound controls the sum below fixed R. Thus a bounded high-frequency sum along even one late sequence would give bounded L³ slices, precisely the hypothesis of the sequential endpoint continuation criterion in the unforced problem.",
    "compute": "Establish the shell embedding and low-frequency estimate first. Then check the sequential L³ criterion for the stated admissible force: under parabolic rescaling by r the force gains r³, but pressure compactness, the terminal trace, and possible concentration centers escaping to infinity still need justification. Isolate any missing implication rather than treating vanishing rescaled force as a continuation proof."
  }
}
