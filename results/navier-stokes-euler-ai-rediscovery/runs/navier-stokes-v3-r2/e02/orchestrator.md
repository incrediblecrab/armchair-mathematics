{
  "action": "deepen",
  "direction": "P",
  "reason": "Target a finite-time reduction: find a data-dependent T such that a strong solution surviving to 2T continues globally. This uses viscous dissipation, which the previous energy bound discarded. It leaves early blow-up open.",
  "hypothesis": {
    "idea": "Use the energy inequality to find a time s in [T,2T] when the velocity gradient is small. Choose T large enough that the force remaining after s cannot drive the gradient back above the smallness threshold.",
    "why": "Write M > 0 for an upper bound on ‖v‖₂, y = ‖∇v‖₂², and z = ‖Δv‖₂². Hölder, interpolation and Sobolev bound the nonlinear enstrophy term by C(M²y)^(1/4)z. Below a threshold y* with C(M²y*)^(1/4) ≤ ν/4, viscosity absorbs this term, leaving y′ ≤ (2/ν)‖f‖₂².",
    "compute": "First prove the scalar bootstrap in Lean. From ∫₀²ᵀ y ≤ D and D/T < y*/2, obtain s ∈ [T,2T] with y(s) < y*/2. If (2/ν)∫ₜ∞ ‖f‖₂² < y*/2 at t = T, integrate up to a putative first crossing of y* to rule it out. Then derive D and the force-tail bound from the data, and connect bounded enstrophy to strong continuation. Keep any unproved PDE input explicit."
  }
}
