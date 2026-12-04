{
  "action": "deepen",
  "direction": "notP",
  "reason": "Test whether failure of P would already have a zero-data counterexample whose force vanishes after a finite time. The previous reduction removes the initial velocity; it does not rule out breakdown escaping to spatial infinity, where smoothness of a proposed witness on each compact set gives no contradiction.",
  "hypothesis": {
    "idea": "For a bad zero-data force, let T be the first breakdown time of its strong solution. Multiply the force by a smooth time cutoff equal to one through T. Show that any global witness for the cutoff force must agree with the strong solution before T and hence be singular at a finite spatial point at T.",
    "why": "The force is in L¹ₜL²ₓ, so the strong energy estimate rules out an infinite-lived strong solution failing only the uniform energy requirement. At finite T, the missing step is a spatially uniform regularity estimate outside a large ball, not an energy bound uniform across cutoff witnesses.",
    "compute": "After absorbing the gradient part of the force into pressure, use the energy estimate to obtain u in L^(10/3) and canonical nonlinear pressure in L^(5/3) on (0,T). Choose one cylinder radius small enough for the bounded projected force, then use the spatial tails of those two integrals to verify forced epsilon-regularity uniformly outside a large ball up to T. Inside the ball, apply the localized comparison estimate on each [0,s], s<T; the single cutoff witness then bounds u there through T. Check that the combined L∞ bound gives strong continuation. This would establish a reduction, not produce a bad force."
  }
}
