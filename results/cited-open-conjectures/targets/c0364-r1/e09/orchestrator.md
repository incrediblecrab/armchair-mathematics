{
  "action": "deepen",
  "reason": "Target the entire leading Weyl orbit, δ₁=λ₁+μ₁−ν₁=1. Its unresolved cases involve ties and leading plateaus. Subtraction along the wall works with either and needs no lower bound on the other slacks.",
  "hypothesis": {
    "idea": "Every residual boundary on δ₁=1 reduces, by subtracting feasible δ₁=0 boundaries, to a boundary with at least four integer hives.",
    "why": "Fix a normalized support cell C with inequalities AᵢB≥bᵢ, including Horn strictness. Any nonzero integral recession direction r is a feasible boundary on δ₁=0. Whenever B−r lies in C, adding one integer hive for r injects the hives for B−r into those for B. Repeated subtraction ends in a slab bᵢ≤AᵢB<bᵢ+Aᵢr with Aᵢr>0. Each such slab has strictly smaller recession dimension, so recursion reaches bounded leaves without a partition-size cutoff.",
    "compute": "Start with the tied supports missed by the positive-leading-gap screen, then cover the leading plateaus. Prune with existing four-hive seeds. Try paired-column directions ((1^j),0;(1^j)) and input swaps first; otherwise use an integral recession ray. Enumerate bounded leaves exactly. Retain the ray and slab inequalities at each split and four tableaux per surviving leaf. For any count-three leaf, save the partitions, all three tableaux and four affinely independent rational hives for verification."
  }
}
