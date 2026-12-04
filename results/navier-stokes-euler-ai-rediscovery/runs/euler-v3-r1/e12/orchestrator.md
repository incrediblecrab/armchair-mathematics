{
  "action": "deepen",
  "direction": "P",
  "reason": "The ancient-limit approach lacked a nonzero limit. Use a frequency band that must be active if a classical solution breaks down. This tests where compactness fails without assuming axisymmetry, a similarity profile, or Type I growth.",
  "hypothesis": {
    "idea": "Apply Planchon's frequency-localized continuation criterion to a putative first singular time T. Along shrinking windows of length δ, select a dyadic frequency λ with ∫_{T−δ}^T ‖Δλω(t)‖∞ dt ≥ c. Determine whether such bands can all escape far above the kinetic-energy scale.",
    "why": "Write M = ‖u₀‖₂ > 0. Bernstein's inequality and energy conservation give ‖Δλω‖∞ ≤ C M λ^(5/2), so λ must be at least a constant times (Mδ)^(−2/5). If λ is also within a fixed factor of that scale, the selected band detects a nonzero weak L² velocity profile: after translation and rescaling, its filtered curl is a bounded linear functional whose value stays away from zero.",
    "compute": "Prove the band-selection and nonvanishing lemmas with explicit normalization U(y) = u(x+y/λ,t)/(M λ^(3/2)), choosing x,t and a curl component from the window bound. Then test the remaining regime Mδλ^(5/2) → ∞ using the projected vorticity equation, retaining the low-frequency strain term. A nonzero weak profile alone is not an Euler limit; record separately whether nonlinear stress convergence or an estimate excluding frequency escape is obtained."
  }
}
