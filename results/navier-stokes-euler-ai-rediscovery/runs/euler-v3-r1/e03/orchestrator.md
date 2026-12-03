{
  "action": "deepen",
  "reason": "Address the uniqueness gap for `notP`: for admissible data with compactly supported vorticity, must every `EulerGlobalSol` agree with the classical Sobolev solution throughout its lifespan? This would make finite-time vorticity blowup in a fixed ball sufficient to rule out every global candidate, without assuming an energy inequality.",
  "direction": "bound",
  "hypothesis": {
    "idea": "Use the uniform kinetic-energy bound to exclude vorticity entering from spatial infinity, then prove short-time propagation of compact vorticity support.",
    "why": "Smoothness controls the forward flow from a compact set for a short time. If almost every backward trajectory reaches the initial slice, vorticity transport makes vorticity vanish outside the transported support. Compact support and smoothness then give the vorticity Sobolev bounds needed for classical uniqueness; the velocity's L² bound removes any harmonic ambiguity.",
    "compute": "First prove a stopped-flow estimate. For 0 ≤ s < t and R > r, let A be the endpoints in B_r whose backward trajectories hit ∂B_R before reaching s. Cauchy–Schwarz along each stopped path and volume preservation before exit give (R−r)² vol(A) ≤ (t−s) ∫ₛᵗ∫|v|² ≤ E(t−s)². Send R to infinity to obtain backward existence almost everywhere. Use continuity to upgrade vorticity vanishing off the transported compact set to pointwise vanishing, then restart the short-time uniqueness argument at each agreement time before the classical lifespan ends."
  }
}
