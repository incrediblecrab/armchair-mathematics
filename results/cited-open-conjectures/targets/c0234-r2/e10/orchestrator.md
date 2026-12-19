{
  "action": "deepen",
  "reason": "The evidence favors equality. The failed padding test did not reach n=37, the first open half-length over F₄. A sparse reflection search tests that case directly with only 140,370 candidates after conjugation.",
  "hypothesis": {
    "idea": "At n=37 there is a reflected word c=(a₁,…,a₁₈,a₁₈²,…,a₁²,1) with at most five aᵢ different from 1 and Q=z³⁷.",
    "why": "The minimum numbers of nonunit entries in the reflected half-words at n=21,25,27,29 were 3,5,3,3. The first matching coefficient forces that number to be odd, and conjugation preserves Q, so the first nonunit may be fixed to ω.",
    "compute": "Enumerate support sizes 1,3,5 (18, 3,264, and 137,088 representatives) and compute Q exactly by the continuant recurrence. For a hit, report the half-word, reconstruct the walk from (1), and verify closure and 37 distinct vertices per side at k=70 and after projection to k=69. This certifies girth 74 at both dimensions. If the sparse screen misses, continue with larger odd supports; even exhausting the reflected class would not exclude an unrestricted circuit."
  }
}
