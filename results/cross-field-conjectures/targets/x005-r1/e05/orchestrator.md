{
  "action": "deepen",
  "reason": "The evidence favors the two-state bound: both enumerations agreed on every profile, and replay reportedly accepted all 111,869. The remaining gap is that the certificate streams are unavailable for independent checking.",
  "hypothesis": {
    "idea": "Every Adam-won acyclic arena with four target sets of size at most two inherits a two-state controller from its projected profile.",
    "why": "The key implication is from a profile to a concrete arena: every legal Eve move must be covered, at least one legal Adam move must be authorized, and the output bit for a concrete edge and input bit must be independent of the actual visited mask.",
    "compute": "Regenerate and persist the three certificate streams, key serialization, and a standalone verifier. Have the verifier reconstruct the expected keys and replay every controller, including same-gap edges. Document why prefix-mask projection preserves successor tests and why retired histories cannot complete all colors. Stop if all keys pass; isolate the first failing key otherwise. A verifier failure alone is not a counterexample."
  }
}
