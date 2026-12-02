{
  "action": "deepen",
  "reason": "At (g,p)=(21,7), a single denominator divisible by 7⁸ disproves the conjecture. The coefficient with last exponent 47 gives both an orbit test and a small direct search: only 15 profiles in that slice are already admissible.",
  "hypothesis": {
    "idea": "A nonconstant tuple in the coefficient [z⁴⁷]F may supply an exponent-8 witness, either directly or after string and dilaton reduction.",
    "why": "The first seven exponents sum to 21. The unique cyclically fixed tuple is (3,3,3,3,3,3,3). If its scaled integral differs from the known scaled coefficient 7 modulo 49, dividing the difference by the orbit size 7 proves that some nonfixed tuple has valuation −8. Agreement does not exclude cancellation.",
    "compute": "Use memoized exact DVV to evaluate 7⁸⟨τ₃⁷τ₄₇⟩₂₁ modulo 49. Regardless of that residue, test all 15 admissible profiles obtained by adding a partition of 7, padded with zeros, to (2,2,2,2,2,2,2). Then scan the remaining partitions of 21 into at most seven parts, padded with zeros. If a tuple of valuation −8 contains τ₀ or τ₁, expand it by string and dilaton and identify an admissible term of valuation −8. Report the explicit profile and reduced rational integral; if none qualifies, rule out only this slice."
  }
}
