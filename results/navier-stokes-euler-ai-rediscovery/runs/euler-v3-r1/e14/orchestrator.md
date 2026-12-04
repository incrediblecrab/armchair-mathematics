{
  "action": "deepen",
  "direction": "notP",
  "reason": "Test whether the child of one forward transfer can drive the next transfer on the same Euler branch. A single triad cannot answer this: if successive frequencies satisfy kₙ₊₂ = kₙ₊₁ + kₙ, their cross product is constant, so their interaction angle collapses as they grow.",
  "hypothesis": {
    "idea": "Use several noncoplanar triads to regenerate a dilated copy of the parent frequencies with polarizations that can drive another generation.",
    "why": "Frequency matching is not enough. For two equal-length parents, the Leray-projected interaction is normal to their plane. Two children produced in the same plane can therefore have the right frequencies for the next transfer but zero coupling. Multiple interaction planes give a concrete way around that obstruction.",
    "compute": "Search small cubic-lattice shells S for paths from S to 2S. For real divergence-free seed coefficients, compute the first nonzero Euler Taylor coefficient on 2S, retaining every interaction tree, including those through modes outside the chosen shells. Feed the resulting coefficients through the dilated calculation to test whether they can drive 4S. For a surviving motif, bound the Taylor remainder and competing transfers on one local solution before attempting localization to ℝ³. Report a cancellation or a certified transfer, not a blowup claim."
  }
}
