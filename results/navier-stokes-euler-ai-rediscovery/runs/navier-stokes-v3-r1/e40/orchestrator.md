{
  "action": "synth",
  "reason": "Neither direction is settled. The verified force estimate and conditional kinetic-energy bound do not construct a global solution or exclude one. The final epoch should target a Lean-checked reduction that applies to both directions.",
  "direction": "bound",
  "hypothesis": {
    "idea": "For every ε > 0, P is equivalent to existence for all admissible data with viscosity one and budget D = ‖u₀‖₂ + ∫₀∞ ‖f(t)‖₂ dt < ε.",
    "why": "The dilation is invertible on solution witnesses, so it transports nonexistence as well as existence. It makes the budget arbitrarily small but leaves the normalized initial L³ norm equal to ‖u₀‖₃/ν; the reduction is not a small-data regularity proof.",
    "compute": "Choose b ≥ 1 with k = b²/ν ≥ 1 and D/(ν√b) < ε. Set a = b/ν and L(y,s) = (by,ks). For w = a(v ∘ L), prove the spatial Laplacian scales by ab² and the one-sided time derivative by ak, including at s = 0. Transport pressure by a², force by ak, and kinetic energy by a²/b³. Apply the inverse dilation to recover the original witness, then compile and audit the equivalence independently of either answer theorem."
  }
}
