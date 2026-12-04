{
  "action": "deepen",
  "reason": "The finite-mode obstruction leaves a specific candidate: the reflection-symmetric formal ring core at μ = −5. Test whether its Taylor series has positive radius of convergence. A positive result would construct a local analytic core, not yet a Navier–Stokes counterexample; divergence would exclude this branch.",
  "direction": "notP",
  "hypothesis": {
    "idea": "Estimate the two oval-area constraints by angular constant terms before taking absolute values. This preserves the cancellations that determine the new harmonic coefficient at each order.",
    "why": "On the ellipse, write w = (3z + z⁻¹)/2 and w* = (z + 3z⁻¹)/2. For p ≥ q, taking the constant term on |z| = 1/√3 gives |CT(wᵖ(w*)ᑫ)| ≤ (√3)^(p+q)(5/3)^q. The excess over the pure-moment scale depends on the smaller exponent, not the total degree.",
    "compute": "Use Lagrange inversion for the level radius to express both area constraints in mixed moments. Combine their bounds with the elliptic coefficient recursion and the exact odd/even multipliers. For h = Σ aᵢⱼxⁱyʲ, target a uniform bound Σ_{i+j=n}|aᵢⱼ| ≤ B R⁻ⁿ with R > 0. If the majorant fails, distinguish loss in the estimate from actual divergence: the latter requires a superexponential subsequence of the coefficients themselves."
  }
}
