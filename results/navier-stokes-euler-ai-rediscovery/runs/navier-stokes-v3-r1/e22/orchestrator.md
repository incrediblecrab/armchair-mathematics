{
  "action": "deepen",
  "reason": "The new core satisfies both resonance conditions. The next test is whether the full linearized Euler equation permits the required signed transport, not whether the phase closes.",
  "direction": "notP",
  "hypothesis": {
    "idea": "Test for a ring-regular mode of azimuthal number 2 that is stationary in the frame rotating at b = 1/2 and has positive limiting torque.",
    "why": "Writing V = U − b∂θ gives curl U = L′(ψ)V. In the rotating frame the linearized equation becomes V × (curl W − L′(ψ)W) = ∇B with div W = 0. Thus V·∇B = 0, and the known phase Φ reduces B to β(ψ)exp(iΦ) on each regular torus without assuming the same form for W.",
    "compute": "Derive the solvability conditions around each closed V-orbit and impose Cartesian smoothness at the ring. Compute lim J(a)/|{L>a}| from the allowed ring jets and compare it with −ν tr H_L + γM/2. If the sign is compatible, prove local existence of a smooth mode realizing those jets; a finite jet alone does not establish transport."
  }
}
