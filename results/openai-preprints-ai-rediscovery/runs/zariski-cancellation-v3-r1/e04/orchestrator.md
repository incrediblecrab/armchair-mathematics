{
  "action": "deepen",
  "reason": "Test the rank of the nonlinear part rather than its degree. A rank-one perturbation of a quadratic admits a concrete critical-point argument in every dimension, even at arbitrarily high degree.",
  "direction": "bound",
  "hypothesis": {
    "idea": "Prove cancellation whenever the cylinder parameter has the form s = q + f(ℓ), where q has total degree at most two, ℓ is a linear form, and f is univariate.",
    "why": "Write ∇s(x) = b + Hx + f′(ℓx)ℓ with H symmetric. The slice identity rules out a zero of this gradient. If b lies outside im H + span(ℓ), separation gives a constant direction v with ∂ᵥs = 1, so the verified rectification and descent arguments apply. If b lies inside, algebraic closure should force a critical point.",
    "compute": "Handle deg f ≤ 2 by the verified quadratic theorem. Otherwise, if ℓ ∉ im H, write b = Hu + cℓ. Symmetry gives z ∈ ker H with ℓz = 1. Choose a root t of f′(t) = −c; then x = −u + (t + ℓu)z is critical. If ℓ ∈ im H, choose Hy = ℓ and Hx₀ = −b. Solve t + (ℓy)f′(t) − ℓx₀ = 0: this polynomial is linear if ℓy = 0 and has degree deg f′ ≥ 2 otherwise. Then x = x₀ − f′(t)y is critical. Formalize this linear-algebra lemma separately from the polynomial chain rule."
  }
}
