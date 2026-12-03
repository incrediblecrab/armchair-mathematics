{
  "action": "extremes",
  "reason": "Test an interior blowup mechanism that needs neither a physical wall nor an exact similarity profile: swirl concentrated on a ring approaching the symmetry axis. The compact-vorticity uniqueness result makes blowup in a fixed ball relevant to `notP`.",
  "direction": "notP",
  "hypothesis": {
    "idea": "Seek smooth, compactly supported axisymmetric initial velocity and a marked fluid particle with q = uθ/r > 0 on which the radial compression A = −uʳ/r stays at least c q for some fixed c > 0.",
    "why": "Angular momentum conservation gives Dq/Dt = 2Aq. The proposed bound forces 1/q to reach zero in finite time. If the particle stays in a fixed ball, this contradicts smoothness there: smooth axisymmetric velocity vanishes in the swirl direction on the axis, so uθ/r stays bounded on each compact space-time cylinder.",
    "compute": "Write η = ωθ/r and ψ = ψθ/r, so Dη/Dt = ∂z(q²), −(∂r² + 3r⁻¹∂r + ∂z²)ψ = η, and A = ∂zψ. Use the resulting five-dimensional Poisson kernel to estimate A along the marked trajectory. Account for both signs of ∂z(q²) and for the exterior vorticity required by compactly supported initial velocity. The decisive test is persistence of A ≥ c q, not compression at time zero."
  }
}
