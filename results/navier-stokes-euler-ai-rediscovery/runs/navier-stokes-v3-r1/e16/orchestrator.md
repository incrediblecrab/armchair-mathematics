{
  "action": "team",
  "reason": "The periodic-displacement obstruction leaves a specific gap: failure of a global displacement need not produce flux on any regular band of angular-momentum levels. Test that gap while pursuing an independent continuation estimate and a Lean lemma useful for counterexample gluing.",
  "direction": null,
  "hypothesis": {
    "idea": "For `notP`, decompose a periodic wave into temporal and azimuthal Fourier modes. On a regular torus band where one mode is nonresonant, construct its displacement locally and test the cancellation identity with `F(L)` supported inside the band.",
    "why": "Time and rotation averaging eliminate cross terms between distinct mode pairs. A modewise argument avoids needing a uniform small-divisor bound for the whole wave. If the flux density is continuous on regular levels, isolated resonant levels cannot sustain a nonzero density there; resonance on an interval and contributions at critical levels remain separate cases.",
    "compute": "1. Derive the one-mode return equation, including the derivative of the return map, and identify where the localized flux identity applies. 2. For `P`, test whether a critical shell with N‖P_(N,2N]u(t)‖₂² ≥ ε forces positive nonlinear energy transfer across N of order ε/N, weighted by exp(−cνN²(t−s)); bound the force term separately and determine whether comparable frequencies must supply the transfer. 3. In Lean, prove that a globally smooth compactly supported space-time force satisfies `AdmissibleForce`, including the within-derivative at t=0 and all real decay exponents."
  }
}
