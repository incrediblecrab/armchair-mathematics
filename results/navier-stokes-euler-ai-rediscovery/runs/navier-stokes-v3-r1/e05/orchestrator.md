{
  "action": "synth",
  "reason": "Use the Fourier restart estimate on an infinite interval rather than a shrinking one. Combined with finite total dissipation, it could give a deadline, determined by the data, by which any first breakdown of the smooth branch must occur.",
  "direction": "bound",
  "hypothesis": {
    "idea": "Write X(g) = ∫ |ĝ(ξ)|/|ξ| dξ. The heat estimate and contraction should give global continuation from any regular time t satisfying X(v(t)) + ∫ₜ^∞ X(f(r)) dr < ν/2.",
    "why": "Splitting the frequency integral at an optimized radius gives X(g) ≤ C√(‖g‖₂‖∇g‖₂). Choose t_f from the force alone so that its remaining integral is at most ν/4. If the branch breaks down at T > t_f, every t in [t_f,T) must have X(v(t)) ≥ ν/4. Thus breakdown requires a positive dissipation rate throughout that interval, not merely a large norm near T.",
    "compute": "Derive t_f from admissible-force decay at derivative orders zero and one. Obtain data-only bounds M on sup ‖v(t)‖₂ and D on ∫₀ᵀ ‖∇v(t)‖₂² dt from the smooth-branch energy identity. Check the infinite-interval contraction constant, then formalize the implication T ≤ t_f + (4C)^4 M² D/ν^4. This leaves earlier breakdown unresolved."
  }
}
