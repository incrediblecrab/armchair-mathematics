{
  "action": "deepen",
  "reason": "The claimed six-vertex certificate would rule out every counterexample with clique number three, not just the templates searched. Its omitted coefficients are the decisive uncertainty; auditing them takes priority over another family search.",
  "hypothesis": {
    "idea": "For every K₄-free graph with δ≥4/9, the recorded edge-root kernel satisfies δ²(4/9−‖A+Y‖²_F/n²)≥17P₁/5898240.",
    "why": "The kernel is PSD, so s⁺≤‖A+Y‖²_F. Below δ=4/9, s⁺≤2m already suffices. Together these bounds would settle r=3.",
    "compute": "Recover the turn-9 certificate and check its decoded SHA-256 against 100b952e4e29f97633c8433e6f905572880e450425234fcd07b81f7a34687180. Independently expand the target using ordered edge roots and six draws with replacement, including collisions. Verify the flag matrices are PSD over the rationals, justify the sign of each density term under δ≥4/9, and check the residual coefficient on all 27,626 labeled K₄-free masks. If the artifact is unavailable, reconstruct the rational certificate from the expansion. A negative residual invalidates that decomposition; it is not a counterexample to (3)."
  }
}
