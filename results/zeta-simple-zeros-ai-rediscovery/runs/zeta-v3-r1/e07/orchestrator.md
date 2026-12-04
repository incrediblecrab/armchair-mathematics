{
  "action": "team",
  "reason": "κ = 0 remains the only verified lower bound. Split this round between the arithmetic diagonal needed for a positive bound and two complementary steps toward an unconditional ceiling of κ ≤ 1.",
  "direction": "bound",
  "hypothesis": {
    "idea": "For the mollified moment, evaluate the terms with hm = kn. Independently, prove S(T) ≤ N(T) from finite divisor support and certify one actual strip zero so the ceiling is nonvacuous.",
    "why": "Writing h = da and k = db with coprime a,b gives exactly m = bℓ and n = aℓ, reducing the diagonal Mellin sum to one shifted zeta factor. On the upper-bound side, one certified zero makes N(T) positive at every later height once finiteness is proved; then ε = (κ−1)/2 excludes every κ > 1.",
    "compute": "First derive the diagonal factor b^(−1/2−α−s) a^(−1/2−β−s) ζ(1+α+β+2s) in its convergence region. Second prove compact finiteness using the analytic extension of (s−1)ζ(s) with value 1 at the pole. Third try a Rouché certificate at c = 1/2 + (2827/200)i, radius 1/100: rigorously bound |ζ(c)| < 1/1000, |ζ′(c)| > 1/2, and sup |ζ″| < 20. These margins make the linear term dominate; the certificate alone would not imply positive density."
  }
}
