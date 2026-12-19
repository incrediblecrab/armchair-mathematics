{
  "action": "team",
  "reason": "The 5,364 hyperbolic pairs already satisfy the positive-witness premise, but their parabolic eligibility was never tested. That is the cheapest decisive check. Two independent searches can target cases where only one eligible neighbor survives.",
  "hypothesis": {
    "idea": "Test whether all positive neighbors lose a common right descent in the hyperbolic pairs, below the two triggering E₈ tops, or at a nonminimal affine G₂ base.",
    "why": "Lowering a top by one Bruhat cover preserves zero defect at a retained base exactly when it removes one reflection label there. It can simultaneously turn a retained neighbor of defect one into a zero if it removes two labels there.",
    "compute": "1. For each of the 5,364 hyperbolic pairs, set J=D_R(x)∩D_R(w) and test every positive upward product tx≤w for J⊆D_R(tx). 2. In E₈/D₇, enumerate maximal tops below the two triggering tops through colength 12, prioritizing covers that preserve a zero base. Recheck all neighbors, since lowering the top can create new positives. 3. For the affine G₂ tops already enumerated, test every comparable maximal base, not just 121212. For any hit, return reduced words for x,w,z, the exact degrees at x and z, and an exhaustive list of eligible upward products with their degrees. Count degrees in [e,w], not in the parabolic quotient."
  }
}
