{
  "action": "deepen",
  "reason": "Size 15 is the first possible failure. Exhausting it for every k tests all remaining shapes, including failures that appear only at large k and would escape another fixed-k sweep.",
  "hypothesis": {
    "idea": "Some size-15 pair with strictly positive proper dominance excess and ℓ(λ)<ℓ(μ) has a negative coefficient.",
    "why": "The prefix and column factorizations reduce every other dominated pair to certified smaller cases. Complementation can reduce the search further, but only when the hook ratio times the smaller entry is itself certified nonnegative.",
    "compute": "Compute the remaining bivariate numerators by horizontal-strip branching and triangular elimination. Apply the finite-k and band/gap checks to each. If a forward difference is negative, test the actual coefficient rather than treating the difference as a witness. Verify any negative [t^d] independently by Macdonald Gram–Schmidt and Hall–Littlewood basis conversion at that same k; report (λ,μ,k,d) and the exact integer."
  }
}
