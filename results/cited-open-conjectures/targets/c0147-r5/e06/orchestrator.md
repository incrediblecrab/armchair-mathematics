{
  "action": "extremes",
  "reason": "The evidence favors positivity. Rather than certify more targets for the same shape, test a regime where three Schur rows must supply almost the entire first Macdonald row. A small dominance upper bound makes an exact scan possible even for long targets.",
  "hypothesis": {
    "idea": "At k=3, take μ=(n−7,σ) for σ⊢7 of length at least four. Test λ with λ₁+λ₂+λ₃=n−7+δ for δ=1,2, retaining λ≤μ≤Γ₃(λ). These are the first two layers inside the first-row support boundary.",
    "why": "Only 45 partitions of n have first row at least n−7. They contain every possible dominator of every chosen μ, so one elimination per n can test all chosen shapes and targets without a variable-count cutoff.",
    "compute": "Start with n=20,24,28. Form inverse Gram entries H_{νλ}=[s_ν]s_λ[(1+q+q²)X] by iterated Littlewood–Richardson coefficients. Eliminate the 45 pivot shapes in descending dominance order, carrying the target columns alongside them. The residual μ,λ entry divided by the μ pivot is [s_λ]P_μ. Multiply by the normalized cell product and scan every coefficient exactly. Recompute any negative scalar independently from (2.1) and (1.1)."
  }
}
