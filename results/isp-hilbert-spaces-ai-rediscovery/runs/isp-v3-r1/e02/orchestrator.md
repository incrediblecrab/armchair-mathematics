{
  "action": "deepen",
  "reason": "Test whether the negative-sign sparse-return model is similar to a contraction. Its arbitrarily long unit-weight runs put the whole unit circle in its approximate point spectrum. A bounded similarity would therefore rule out this candidate by the Brown–Chevreau–Pearcy theorem, despite the absence of eigenvectors for both T and T*. This would not decide P.",
  "direction": "bound",
  "hypothesis": {
    "idea": "Use a diagonal similarity constant on each block. Internal edges remain isometric, and their outputs are orthogonal to all block-end outputs, so only the block-end operator needs a norm estimate.",
    "why": "On [s_j,s_{j+1}), take the trial multiplier d_j = sqrt(j!/(j+1)). At r=1 the transformed forward weight at end j is a_j = 1/sqrt(j+1), and the transformed return weight b_j satisfies |b_j|²/(1−a_j²) = j/(j+1)!. These terms sum to one, so weighted Cauchy–Schwarz bounds the block-end operator by one for either sign. The multipliers are unbounded, but r<1 supplies slack for truncation.",
    "compute": "Freeze d_j at d_N for j>N. Compare the resulting r=1 block-end operator to the untruncated one in operator norm: bound the forward-weight error by the supremum of the tail differences and the return-row error by their ℓ² norm. Show both vanish as N grows. At the actual r, column j gains a factor r^j, so choose N with r(1+error)<1. Verify the unit-circle approximate eigenvectors on internal runs and distinguish this model exclusion from either requested Lean theorem."
  }
}
