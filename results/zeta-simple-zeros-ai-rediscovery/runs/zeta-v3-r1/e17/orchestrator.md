{
  "action": "team",
  "direction": "bound",
  "reason": "κ = 0 remains the only verified unconditional bound. Split this round between the off-diagonal estimate for a positive κ and two complementary lemmas toward the ceiling κ ≤ 1. The latter route needs no numerical enclosure of ζ.",
  "hypothesis": {
    "idea": "For the off-diagonal, average the divisor weights instead of bounding them pointwise. For the ceiling, seek a positive-ordinate critical-line zero by showing that the Fourier transform of the completed theta kernel cannot have constant sign.",
    "why": "Writing X = T^(1999/2000), the cutoff qr ≤ X² leaves a saving: X²/T = T^(999/1000). For the independent ceiling argument, a nonnegative Fourier transform forces Φ(iy) ≥ Φ(0) throughout the strip of analyticity of an even Schwartz kernel Φ. The theta transformation at the cusp −1 instead predicts Φ(iy) → 0 while Φ(0) > 0.",
    "compute": "1. Prove the finite off-diagonal sum bound for comparable q ≠ r: use |log(q/r)| ≥ |q−r|/max(q,r), then 2τ(q)τ(r) ≤ τ(q)²+τ(r)² and ∑_{n≤x}τ(n)² ≤ ∑_{n≤x}τ₄(n) ≪ x(1+log x)³. Target O(X²(1+log X)³/T) after two integrations by parts, keeping the analytic weight hypotheses explicit. 2. Prove the Fourier positivity lemma in Lean: Fourier inversion gives (−1)^j Φ^(2j)(0) ≥ 0, so the Taylor series gives Φ(iy) ≥ Φ(0) for 0 ≤ y < π/4. 3. For Φ(u) = (d²/du²−1/4)[exp(u/2)∑_{n∈ℤ}exp(−πn²exp(2u))], prove Φ(0) > 0 and the cusp limit using the shifted Gaussian Poisson formula at τ = i exp(2iy) → −1. Track the Fourier identification with completed ξ separately: the cusp limit alone is not a zeta-zero certificate."
  }
}
