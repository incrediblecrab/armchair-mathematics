{
  "action": "team",
  "reason": "It suffices to test dominance covers: every other difference telescopes. The key is to test the full product cone, since a negative Jack-basis coefficient alone does not certify nonmembership.",
  "hypothesis": {
    "idea": "Test three regimes in parallel: (1) σ=0 with τ=1/2 or 1, using monomial orbit products; (2) σ=1 with τ=∞, using Schur products and the elementary-product target; (3) τ just above σ=1, looking for a cover difference that immediately leaves the cone.",
    "why": "For a degree-d target, homogeneity lets us retain only degree-d products. Evaluation at the all-ones vector then rules out every product without a difference factor: each such product evaluates to 1, all others to 0, and the target to 0. This gives a finite exact cone in each test.",
    "compute": "Start with n=3,4 and degrees 6–9, where dominance already has incomparable partitions. Enumerate degree-d products using cover differences and normalized Jack factors. In the near-equal regime, seek a rational functional L nonnegative on every product, zero on the σ cover difference, and negative on its τ derivative at σ. If found, choose an explicit rational τ>σ. In every regime, require exact nonnegative pairings on all retained products and an exact negative pairing on the target."
  }
}
