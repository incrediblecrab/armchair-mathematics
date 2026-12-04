{
  "action": "extremes",
  "reason": "Pursue notP by testing a collapsing velocity field against the PDE itself. The energy-preserving collapse scale gives a concrete test that the scalar blow-up profile did not face: can the first viscous correction be matched without singular forcing?",
  "direction": "notP",
  "hypothesis": {
    "idea": "Set τ = T−t, y = (x−x₀)/τ^(2/5), and seek v = τ^(−3/5)(U(y) + τ^(1/5)W(y) + …) with divergence-free, finite-energy profiles.",
    "why": "The leading profile preserves spatial L² energy. Viscosity enters at relative order τ^(1/5), while an admissible force enters no earlier than τ^(8/5). Thus neither the leading Euler equation nor the first viscous mismatch can be repaired by choosing the force.",
    "compute": "Test against compactly supported divergence-free fields to eliminate pressure and derive both profile equations. For sufficiently decaying profiles, check the necessary energy identity ⟨U,W⟩₂ = 5ν‖∇U‖₂². This rules out a nonzero exact single-profile collapse with W=0; the substantive target is a nonzero U for which the full first-correction equation is solvable, not merely its energy identity."
  }
}
