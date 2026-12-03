{
  "action": "extremes",
  "direction": "P",
  "reason": "Study the injective, dense-range quasinilpotent case. It removes spectral splitting but gives a small norm ratio that the finite-compression approach did not exploit. This is a subcase; neither Lean theorem is proved.",
  "hypothesis": {
    "idea": "Fix a unit vector e and 0 < ε < 1. Let x_n minimize ‖x‖ subject to ‖Tⁿx − e‖ ≤ ε, and set y_n = Tⁿx_n, r_n = e − y_n. Seek a subsequence on which the iterated limit lim_i lim_j ⟨Tᵏy_{n_i}, r_{n_j+1}⟩ vanishes for every k ≥ 1.",
    "why": "Quasinilpotence gives a subsequence with ‖x_n‖/‖x_{n+1}‖ → 0. Optimality then gives vanishing diagonal pairings, but diagonal vanishing alone does not pass to weak limits. The iterated limit does: weak limits y and r are nonzero since ‖y − e‖ ≤ ε and Re⟨e,r⟩ ≥ ε². Injectivity gives Ty ≠ 0, and its closed polynomial orbit lies in r⊥.",
    "compute": "Start with the exact residual formula r_n = (I + λ_n Tⁿ(Tⁿ)*)⁻¹e, with λ_n chosen so ‖r_n‖ = ε. When the power Gramians have a common orthonormal eigenbasis, each residual coordinate is bounded by the corresponding |e_j|, giving norm precompactness and justifying the limit passage. Then test whether the mixed pairings can be controlled without a common eigenbasis or norm precompactness."
  }
}
