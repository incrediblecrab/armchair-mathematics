{
  "action": "deepen",
  "reason": "A single genus-23 scan can settle both open pairs (23,5) and (23,7). It tests for a deficit as well as an excess, unlike testing only the predicted witnesses.",
  "hypothesis": {
    "idea": "Test whether ν₅(D₂₃) differs from 11 or ν₇(D₂₃) differs from 7.",
    "why": "The top-degree condition is Σ(aᵢ−1)=66. The 2,323,520 partitions of 66 therefore cover every relevant tuple up to permutation.",
    "compute": "For each partition λ, set aᵢ=λᵢ+1, compute the full intersection number I by exact memoized DVV, and tally max(0,−νₚ(I)) for p=5,7. If an exponent exceeds its prediction, independently recompute that tuple and report its reduced fraction. Otherwise report both histograms and a maximizing tuple for each prime; a maximum below prediction is a deficit certificate only with the exhaustive tally."
  }
}
