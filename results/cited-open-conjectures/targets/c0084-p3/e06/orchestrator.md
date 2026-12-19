{
  "action": "deepen",
  "reason": "The D₅ near miss has exactly one detector for the parabolic omitting the branch node. The insertion searches tested only selected higher-rank pairs. An exhaustive search with that same parabolic structure needs just 240, 672, and 1,792 quotient vertices in D₆, D₇, and D₈, respectively.",
  "hypothesis": {
    "idea": "Some branch-node maximal parabolic in D₆–D₈ admits a zero-defect start below a positive witness with no eligible positive detector. Vary both endpoints independently rather than preserving the D₅ insertion pattern.",
    "why": "For J omitting node n−2, the quotient is the orbit of λ=e₁+⋯+eₙ₋₂: signed vectors with exactly two zero coordinates and all other entries ±1. This makes every top and start accessible without enumerating the full Weyl group.",
    "compute": "Store the minimal representative b for each orbit point bλ and precompute quotient Bruhat order. For every minimal a and b≥a, take w=w₀a, x=w₀b. With π the minimal right-coset projection, compute q_w(x)=ℓ(a)−#{t∈T : a≰π(tb)}, counting every reflection. This is exact because a≤tb iff a≤π(tb). For each zero start b, mark whether some c∈[a,b] has q_w(w₀c)>0. If so, test all reflections with a≤tb<b and tb=π(tb); the last equality is essential for detector eligibility. For any failure, output a,b,c,J and independently recount the full degrees at x, the witness, and every eligible neighbor."
  }
}
