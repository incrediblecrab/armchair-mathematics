{
  "action": "deepen",
  "reason": "Test p=29, the smallest prime not excluded in the log. If planar capacities alone leave survivors, count the mixed directions forced by two sections sharing the same axis before attempting a spatial search.",
  "hypothesis": {
    "idea": "Every surviving p=29 budget is incompatible with a common axial set and the mixed directions of its occupied sections.",
    "why": "Write off-axis points in two sections as x e₁+y eᵢ and u e₁+v eⱼ. Their mixed direction is encoded exactly by ((u−x)/y,v/y), since its eᵢ coefficient normalizes to −1. At most r−2 values of v/y can land in other occupied section planes. Even after discarding the r−2 largest ratio classes, the remaining distinct encodings must fit in the outside budget E=28−Σdᵢ.",
    "compute": "Check the capacity implementation against the p=23 rows, then enumerate sorted p=29 budgets for k=3,…,7. Compute capacities only where needed, requiring all sections to use one axial set A. For surviving section pairs, reject if their distinct mixed encodings exceed 28−dᵢ−dⱼ or fail the ratio-class bound. Preserve relative alignments on A. Extend only compatible survivors; report a violation only with 29 explicit points, a nonzero affine-frame determinant modulo 29, and the exact normalized direction set."
  }
}
