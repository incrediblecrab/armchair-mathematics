{
  "action": "deepen",
  "reason": "Test the multiplicity-13 hypothesis at m=7 before attempting a full pair-profile census. It turns the 24- and 25-pair layers into one finite feasibility problem; even a failure produces a specific profile for endpoint testing.",
  "hypothesis": {
    "idea": "Every 24-term multiset P in C₇² that avoids a 14-term zero sum and misses some 12-term sum has a point of multiplicity 13.",
    "why": "Translation normalizes the missing 12-term sum to zero while preserving 14-term zeros. Multiplicity 14 is impossible. Multiplicity 12 is also excluded: translate that point to zero; the other 12 terms must be zero-sum-free, since any zero sum among them has length at least two and pads to 14. Their subset sums cover C₇² by D(C₇²)=13, and all pad to length 12. A 25-term obstruction would have a 24-term deletion with maximum multiplicity at most 12, contradicting the hypothesis.",
    "compute": "Search exactly over 49 multiplicities bounded by 11 and totaling 24. For each candidate, use subset-sum DP to extract a zero sum of length 12 or 14 and forbid every profile containing that witness; retain an infeasibility certificate or a surviving profile. For multiplicity 13, translate to P=0¹³Q: Q is zero-sum-free of length 11, and each missing sum t makes Q·(−t) zero-sum-free of length 12. Enumerate Q by deleting one term from those maximal sequences, then apply the singleton and split-pair constraints. Count a refutation only for an explicit length-55 sequence in C₂⊕C₁₄² with exact indexed N₂₈=0."
  }
}
