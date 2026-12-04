{
  "action": "deepen",
  "direction": "bound",
  "reason": "Target the exceptional fibers in the near-two-hit reduction. The key is to reconstruct polynomial values, not just signs: a value residual can gate the sign error exactly without charging its entire mass to the Walsh tail.",
  "hypothesis": {
    "idea": "Start with the many-slope case, where the two decoded pivot points are fixed. On each pivot slice reconstruct an affine score q from the weights (1±A_i)/2, including the pivot parity and normalization. Prove q=p on good fibers and take q=0 off the decoded points. With r=p−q, the exact identity sgn₀(p)−sgn₀(q)=sgn₀(r²p)−sgn₀(r²q) represents the error by two degree-O(d) ternary thresholds.",
    "why": "Both gated thresholds vanish on good fibers. On bad fibers their supports are contained respectively in the actual hits and the decoded hits, so their combined mean support is O(ρδ). This makes δ multiply the unknown normalized tail constant rather than appear as an additive error independent of k.",
    "compute": "Let K_n be the maximum normalized tail ratio through dimension n. After fixing the d pivot bits, use Parseval to bound the level-k tail by the mean slice tail at k−d. For k>2d, derive an explicit bound A+BδK_{n−d} on the original ratio. Find a cutoff with Bδ<1/2, which would exclude this regime as a new record above 2A without assuming P. Then test the same value reconstruction after the low-slope freezing step."
  }
}
