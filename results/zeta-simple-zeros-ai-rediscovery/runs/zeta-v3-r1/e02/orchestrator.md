{
  "action": "team",
  "reason": "Target κ = 1/20 with a linear Levinson auxiliary function. Unlike a count of all critical-line zeros, this method can certify simplicity: at a multiple zero, both ζ and ζ′ vanish. Split the work into the contour inequality, the mollified mean-square estimate, and the explicit constant calculation.",
  "direction": "bound",
  "hypothesis": {
    "idea": "Use shift R = 1, mollifier length exponent θ = 1/3, and polynomials P(u) = u and Q(v) = 1 − v. Seek the simple-zero bound κ ≥ 1 − log C, where C is the normalized mollified second moment.",
    "why": "The linear choice of Q uses no derivative beyond ζ′. The predicted moment has enough slack for 1/20; the main uncertainty is proving the analytic estimates in Lean, not optimizing parameters.",
    "compute": "Check in Lean that the candidate main term C = 1 + 3∫₀¹∫₀¹ exp(2v)(1 − v − uv/3)² du dv equals (14 exp(2) − 59)/18 and is less than exp(19/20). Independently identify the exact Mathlib inputs or missing lemmas for the contour inequality and the moment upper bound. The integral calculation alone does not establish a positive density."
  }
}
