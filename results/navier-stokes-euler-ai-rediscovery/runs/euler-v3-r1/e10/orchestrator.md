{
  "action": "deepen",
  "direction": "notP",
  "reason": "Test whether the degree-six pressure mismatch is forced by Euler or is an artifact of the pure-swirl shell. Matching the first time derivative on the whole core is a concrete next step; matching finitely many derivatives would not prove collapse.",
  "hypothesis": {
    "idea": "Add disjoint, smooth, axisymmetric meridional shells to the affine-core construction. Seek compactly supported solenoidal data for which both p(0) and ∂ₜp(0) match the collapsing affine solution throughout the unit ball, modulo spatial constants.",
    "why": "Reversing one disjoint shell preserves u⊗u pointwise, so it preserves the initial pressure and uₜ = −div(u⊗u) − ∇p. But it reverses that shell’s contribution to ∂ₜ(u⊗u) = uₜ⊗u + u⊗uₜ. This gives a way to vary the pressure derivative without spoiling a calibrated initial pressure.",
    "compute": "Use shell profiles with finitely many angular harmonics. Compute uₜ with the full nonlocal pressure, then enumerate every interior harmonic coefficient of both pressure residuals, not just degree six. For Q = 5r²/8 − z² at unit initial collapse time, certify a simultaneous zero for p(0) − Q and ∂ₜp(0) − 2Q modulo constants, using exact moments or interval Newton. If the shell family fails, identify the coefficient relation that obstructs it."
  }
}
