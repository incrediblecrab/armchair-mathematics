{
  "action": "deepen",
  "reason": "At (g,p)=(10,5), the upper bound first permits an excess, and all 3,010 admissible profiles can be checked exactly. This settles the pair whether the formula overestimates or underestimates the exponent.",
  "hypothesis": {
    "idea": "Test whether ν₅(D₁₀)=6 rather than the predicted 5.",
    "why": "The dimension condition is Σ(aᵢ−1)=27. Since aᵢ≥2 and the integral is symmetric, partitions of 27 enumerate every potentially nonzero integral up to relabeling.",
    "compute": "For each partition λ of 27, compute the integral with exponents aᵢ=λᵢ+1 by memoized exact-rational DVV recursion. Record the histogram of reduced-denominator exponents and verify its counts sum to 3,010. Report a maximizing profile and its reduced fraction. If its exponent is 6, independently recompute that profile and give the nonzero residue of 5⁶I modulo 5."
  }
}
