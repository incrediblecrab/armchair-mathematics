{
  "action": "synth",
  "reason": "At N=57, test whether the proven obstructions jointly rule out 13 hits before computing more curve ranks. Every surviving mask contains five hits in a span of at most 18, so even a satisfiable result can narrow the next rational-point search.",
  "hypothesis": {
    "idea": "The short-progression bounds, forbidden quadruples and sextets, and same-sum pair restrictions may be incompatible with 13 hits when imposed together.",
    "why": "Translate the first hit to 0. The last hit must be at L in {52,53,54,55,56}, since Q(52)=12. In each case the published bounds apply to every arithmetic subprogression of the mask, not just contiguous windows.",
    "compute": "For each L, encode exactly 13 hits with both endpoints selected. Impose the published bounds on every subprogression of length at most 52 and forbid affine copies of certified impossible patterns. For each sum s, allow at most three distinct hit pairs unless there are exactly four with a listed surviving difference set. If all five instances are unsatisfiable, retain checkable proofs. Otherwise find a cover of the surviving masks by unresolved five-in-19 shapes and verify the cover by forbidding those shapes and rerunning the solver. A surviving mask is not a counterexample."
  }
}
