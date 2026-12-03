{
  "action": "deepen",
  "reason": "At (g,p)=(13,5), the restricted family reaches exponent 5 while the conjecture predicts 6. Genus 11 showed that such a gap can be a sampling artifact. An exact census of 17,977 partitions decides the question without assuming which family contains a maximizer.",
  "hypothesis": {
    "idea": "Test whether ν₅(D₁₃)=6, checking for both a deficit and an excess.",
    "why": "The partitions λ of 36 index every eligible top-degree correlator at genus 13 via aᵢ=λᵢ+1. Their reduced denominators therefore give D₁₃ exactly.",
    "compute": "Use exact DVV recursion with labeled multiplicities. Check the partition count and degree condition, accumulate the denominator LCM, and retain a maximizing tuple and its reduced fraction for each prime. Compare the LCM factorization with the prediction for every prime p≥5. For an excess, report the offending fraction; for a deficit, provide the reproducible exhaustive LCM computation."
  }
}
