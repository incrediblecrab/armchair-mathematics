{
  "action": "blueprint",
  "direction": "bound",
  "reason": "Target κ = 3/10 by attacking the missing mollified mean-square estimate. A linear auxiliary function is important for simplicity, and its predicted mean square is strictly below the threshold needed for this target. The verified bound remains κ = 0.",
  "hypothesis": {
    "idea": "Fix L = log T, θ = 49/100, and σ = 1/2 − 1/L. Set V(s) = ζ(s) + ζ′(s)/L and M(t) = ∑_{n ≤ T^θ} μ(n)(1 − log n/(θL)) n^(−1/2−it). Prove an upper bound for the average of |V(σ+it)M(t)|² on [T,2T], uniformly for all large real T.",
    "why": "For the linear choices P(x) = x and Q(v) = 1−v, the predicted constant is C = 1/2 + (exp(2)−5)/(4θ) + θ(exp(2)−1)/12 < exp(7/10). Thus the standard simple-zero estimate 1−log C would exceed 3/10. The numerical margin is not itself a density proof.",
    "compute": "Split the Lean work into the diagonal evaluation for the shifted mollified second moment, the integrated off-diagonal error for θ < 1/2, and the transfer to ζ′ by Cauchy's formula with error uniform in both complex shifts. Check the normalization by recovering C = 1 + θ⁻¹∫₀¹∫₀¹ exp(2v)(1−v−θxv)² dx dv. Prioritize a standalone analytic estimate over another reduction that assumes the moment bound."
  }
}
