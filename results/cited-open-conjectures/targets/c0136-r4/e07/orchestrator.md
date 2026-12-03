{
  "action": "deepen",
  "reason": "At (g,p)=(14,5), the smallest unresolved pair, the only possible exponents are 7 and 8. A single nonzero residue certifies a counterexample, and the search can settle the pair even if every residue vanishes.",
  "hypothesis": {
    "idea": "Test whether one of the 1,684 partitions of 39 with parts at least 2 and length 9–19 gives a denominator divisible by 5^8.",
    "why": "The small-mark and ranked-tree reductions leave only these partitions as possible first failures. The one-tail integral ⟨τ₂⁷τ₃₃⟩₁₄ already attains exponent 7.",
    "compute": "For each partition λ, use exact labeled DVV to compute I=⟨∏τ_(λᵢ+1)⟩₁₄ in lowest terms. On the first hit, independently verify the tuple and reduced fraction. If there is no hit, reuse the recursion cache to check all 31,185 partitions of 39 and report the maximum directly from the defining lcm, without relying on either reduction."
  }
}
