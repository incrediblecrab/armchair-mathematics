{
  "action": "synth",
  "reason": "Target the unexamined rank-six fibers of dimensions 6–10. A four-tableau boundary excludes every boundary above it by hive translation, even when it lies on a different face. This lets the lower-rank and lower-dimensional results prune the search without a partition-size cutoff.",
  "hypothesis": {
    "idea": "Every boundary in these rank-six face interiors dominates an integral boundary with four tableaux. One explicit seed, padded from rank five, is λ=(4,3,2,1,0,0), μ=(2,1,1,1,0,0), ν=(5,4,3,2,1,0), with coefficient four by the Pieri family.",
    "why": "For integral boundaries x and b satisfying the trace equation, saturation gives an integral hive for x−b exactly when x−b satisfies all dominance and Horn inequalities. Thus four tableaux for b certify c(x)≥4 throughout b+C, where C is the Horn cone.",
    "compute": "Seed the search with verified four-tableau boundaries. On each target face, find a minimum-size uncovered integral x: for every seed b require at least one primitive integral facet form L to satisfy L(x)≤L(b)−1. If x has four tableaux, save them and add x as a seed. If it has exactly three, certify its fiber dimension d and compute exact stretched counts through M=d until both laws are ruled out. For exhausted faces, retain the seeds and integer-infeasibility certificates rather than just totals."
  }
}
