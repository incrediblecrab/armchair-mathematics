{
  "action": "deepen",
  "reason": "Close the specific gap in the positive reduction: diagonal recovery is checked, but it does not imply stability for independent block variables. A one-variable splitting lemma gives a direct Lean target without assuming a multivariate polarization theorem.",
  "direction": "P",
  "hypothesis": {
    "idea": "For a real-stable polynomial F of degree at most m > 0 in z, prove that G = F + (w − z)∂zF/m is real-stable. Setting w = z recovers F; G is affine in w and has degree at most m − 1 in z. Iterate to obtain a homogeneous multiaffine stable lift and use the checked rename lemmas to pull its pencil back.",
    "why": "Fix the other variables in the open upper half-plane. The resulting univariate polynomial is nonzero and all its roots α lie in the closed lower half-plane. Thus stability of one split reduces to a scalar inequality that still works when specialization drops the degree.",
    "compute": "For Im z = y > 0, set bⱼ = 1/(z − αⱼ) over roots counted with multiplicity and S = Σbⱼ = F′(z)/F(z). Prove −Im S ≥ y Σ|bⱼ|² and |S|² ≤ m Σ|bⱼ|² by Cauchy–Schwarz. If S = 0 then G = F ≠ 0; otherwise G = 0 forces w = z − m/S, with Im(m/S) ≥ y, contradicting Im w > 0. Check the iterated lift for real-stable inputs only; changing a general hyperbolic input to stable coordinates and representing the resulting multiaffine cones remain separate obligations."
  }
}
