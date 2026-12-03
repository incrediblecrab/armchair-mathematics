{
  "action": "deepen",
  "reason": "The staircase gave the largest observed cancellation in both ranks 8 and 9, but the worst weight moved from the boundary to the center. Rank 10 is the next test; searching only the central weight risks missing another shift.",
  "hypothesis": {
    "idea": "For the staircase family λ=2ρ, accumulated negative Schur contributions may eventually outweigh the positive contributions at a single weight. Test n=10 first, with λ=(18,16,14,12,10,8,6,4,2,0).",
    "why": "Exact Schur branching can rule out many weights at once: after fixing some exponents, if every remaining Schur coefficient at degree k is nonnegative, no completion of those exponents can be a witness.",
    "compute": "Compute the signed Schur expansion by degree. Test α=(9,9,9,9,9,9,9,9,9,9) first and record its largest exact Q/P. Then search all dominant α in degrees having a negative Schur entry: fix exponents from smallest to largest, branch by interlacing, and sum contributions to each remaining shape before pruning any branch. Prune a degree only when all its remaining coefficients are nonnegative or no dominant completion exists. Verify any negative leaf independently by fixed-content Hall–Littlewood branching. If rank 10 is exhausted, apply the same search to the rank-11 staircase."
  }
}
