{
  "action": "team",
  "reason": "Two positive approaches can be tested independently of the quintic classification. For the negative direction, search for actual septics rather than more necessary shell profiles.",
  "direction": null,
  "hypothesis": {
    "idea": "For P, try fractional covers by monochromatic subcubes and, separately, a permutation-invariant degree-four sum-of-squares certificate. For notP, search for an antipodal septic using orthogonal arrays.",
    "why": "If nonnegative subcube weights sum to one at every point, sampling a cell with probability proportional to its weight times its size gives singletonSum² ≤ expected codimension by total variance and Cauchy–Schwarz. Thus a cover of expected cost O(degree) suffices without a decision tree. Independently, the Fourier identities from f²=1 give exact constraints for a moment relaxation. On the negative side, multiplying f by full parity turns degree ≤7 into exact vanishing of every coefficient of size < n−7.",
    "compute": "First solve the cover LP on low-degree examples and inspect its dual. Separately test whether the moment relaxation recovers the sharp cubic bound 3/2 before attempting general degree. For septics, impose the parity-twisted vanishing equations on Boolean orbit variables for small cyclic symmetry groups, enforce antipodality, and maximize 64·singletonSum. A score ≥170 gives a seed to verify and iterate; infeasibility excludes only the searched symmetry class."
  }
}
