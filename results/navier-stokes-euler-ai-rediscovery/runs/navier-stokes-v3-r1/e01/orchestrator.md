{
  "action": "team",
  "reason": "Before pursuing a global regularity proof, test whether the formal statement differs materially from the standard PDE. In parallel, establish what the zero-force case implies and whether forcing can obstruct the energy bound.",
  "direction": null,
  "hypothesis": {
    "idea": "Audit the operators at the time boundary, formalize the zero-force reduction, and test the strongest apparent obstruction from forcing.",
    "why": "The reduction identifies an open problem that a proof of P would solve, but does not rule out a forced counterexample to P.",
    "compute": "1. Check the elaborated Laplacian, divergence, time derivative at zero, and MemLp integrand against their stated meanings. 2. Prove AdmissibleForce for f = 0 in Lean and specialize P to arbitrary admissible initial data. 3. Use decay with m = 0 and K = 3 to bound ‖f(·,t)‖₂ by C′(1+t)^(-3/2); this tests whether infinite accumulated L² forcing is possible without assuming any solution exists."
  }
}
