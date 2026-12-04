{
  "action": "deepen",
  "reason": "A mild-branch breakdown would not by itself prove `answer_notP`: the definition permits any smooth witness with bounded energy. Test whether every such witness satisfies the energy inequality and hence agrees with the mild branch before breakdown. This targets the witness gap without assuming pressure decay or finite total dissipation.",
  "direction": "notP",
  "hypothesis": {
    "idea": "Leray-project the force and recover the quadratic pressure up to a time-dependent constant. After testing in time, show that the remaining harmonic pressure gradient belongs to an inhomogeneous negative Sobolev space and therefore vanishes.",
    "why": "With canonical pressure, the local energy identity tested against a cutoff ψ_R⁴ may control its own boundary flux: ∇(ψ_R⁴) contributes ψ_R³/R, while the dissipative term controls ∇(ψ_R²v). Only the unweighted L² velocity norm is needed outside the cutoff.",
    "compute": "For the quadratic pressure π, M = ‖v‖₂ and G = ‖∇(ψ_R²v)‖₂, prove ‖ψ_R³π‖₂ ≤ C(M^{1/2}G^{3/2} + R⁻¹M^{3/2}G^{1/2} + R⁻³ᐟ²M²). Commute ψ_R³ through the double Riesz transform: bound the first cutoff difference by the order-one Riesz potential of ψ_R²|v|² divided by R, and the quadratic remainder by an L² kernel of norm O(R⁻³ᐟ²). Test whether Young's inequality then yields dissipation uniformly in R and makes the integrated boundary flux vanish. If so, apply weak–strong uniqueness. This would exclude alternative witnesses at a finite singular center, not construct singular data."
  }
}
