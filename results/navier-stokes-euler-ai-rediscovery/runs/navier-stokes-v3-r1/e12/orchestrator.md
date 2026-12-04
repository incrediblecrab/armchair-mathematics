{
  "action": "extremes",
  "reason": "Target Type-I blowup first. The earlier alignment criterion uses a supremum over vorticity pairs; viscosity instead controls an integral of direction variation through the evolution of ∫|ω|. Velocity doubling times give a way to test whether that variation must concentrate, without assuming a self-similar profile.",
  "direction": "bound",
  "hypothesis": {
    "idea": "Normalize ν=1 and assume √(T−t)‖u(t)‖∞ ≤ M. At the first time tₙ that ‖u‖∞ reaches 2ⁿ, set rₙ=2⁻ⁿ and choose xₙ with |u(xₙ,tₙ)| ≥ 3·2ⁿ/4. Test whether some R(M), c(M)>0 force ∫_{Q_{Rrₙ}(xₙ,tₙ)} |ω||∇(ω/|ω|)|² ≥ c(M)rₙ at every sufficiently late doubling, integrating only where ω≠0.",
    "why": "After rescaling, the velocity is bounded by one throughout the past. The preceding half-height time lies at most 4M² rescaled time units back, so a limit must retain genuine velocity growth. If normalized direction dissipation vanishes on expanding cylinders, spatial analyticity should promote alignment on one nonzero-vorticity patch to alignment throughout each time slice. The key rigidity step is then to derive a fixed two-dimensional flow and apply the bounded ancient 2D mild-solution Liouville theorem; a constant limit cannot exhibit the recorded growth.",
    "compute": "Argue by contradiction with R→∞ and normalized dissipation tending to zero. Pass to a bounded ancient unforced mild limit, keeping the half-height slice and endpoint value. Prove alignment persists in time, treating zero-vorticity slices separately. Compare the resulting lower bound with the global angular-dissipation budget from the regularized |ω| identity: Σrₙ is finite, so this would establish a necessary concentration mechanism, not exclude blowup by itself."
  }
}
