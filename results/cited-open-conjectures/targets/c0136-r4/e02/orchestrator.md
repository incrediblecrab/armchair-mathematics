{
  "action": "deepen",
  "reason": "At (g,p)=(10,5), the weighted evaluation rules out a deficit but could hide an excess through cancellation. A single exhaustive coefficient computation can decide the pair either way.",
  "hypothesis": {
    "idea": "Some eligible genus-10 correlator has reduced denominator divisible by 5^6, exceeding the predicted exponent 5.",
    "why": "The positive parts a_i−1 sum to 27, so the 3,010 partitions of 27 cover every eligible top-degree tuple up to permutation.",
    "compute": "For each partition λ of 27, compute I=⟨∏τ_(λ_i+1)⟩_10 by exact memoized DVV, preserving labeled multiplicities. Track the maximum of ν_5(denom(I)) and an attaining tuple. If it exceeds 5, report the tuple, reduced fraction, and exact exponent; otherwise report the exhaustive maximum and a tuple attaining 5, certifying equality at this pair."
  }
}
