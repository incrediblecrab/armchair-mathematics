{
  "action": "deepen",
  "reason": "At (g,p)=(21,7), the prediction is 7 and the known upper bound is 8, so one tuple with exponent 8 would settle the question. The same genus-21 computation tests p=5 without a second recursion.",
  "hypothesis": {
    "idea": "Test whether ν₇(D₂₁)=8 rather than 7, while also checking ν₅(D₂₁) against 10.",
    "why": "The degree condition is Σ(aᵢ−1)=60. Thus the 966467 partitions of 60 index every admissible top-degree tuple up to permutation, making a deficit as well as an excess decidable.",
    "compute": "For each partition λ of 60 set aᵢ=λᵢ+1. Use shared memoized exact DVV on sorted tuples to compute N=B·I, where B=24²¹·21!·∏(2aᵢ+1)!!. Track max(0,νₚ(B)−νₚ(N)) and a maximizing tuple for each prime. If an exponent exceeds its prediction, return that tuple and its exact reduced integral immediately. Otherwise finish all 966467 partitions and report both maxima, their witnesses, and reproducible enumeration code so any deficit can be verified."
  }
}
