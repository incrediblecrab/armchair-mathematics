{
  "action": "deepen",
  "reason": "The rank-nine binary endpoints have disjoint root gaps, but every block switch tested so far coupled two changes: thinning the e₁ fiber and filling the other fibers. Two independent masks remove that constraint while keeping an exhaustive search to 1,056 mask-pair orbits.",
  "hypothesis": {
    "idea": "Let K=F₂^(r−4), D=F₂⁴, and fix a surjection π:K→Q=F₂³. For masks B,C⊆Q, retain all four columns (0,eᵢ). For every other nonzero column (k,v) in K⊕D, retain it exactly when either v=e₁ and π(k)∈B, or v≠e₁ and π(k)∈C. The previous search tested only B=Q\\C.",
    "why": "Blocks in B∩C are fully populated; blocks outside B∪C contain only their fixed anchors, if any. This tests whether concentrating additions and deletions in different blocks can cause a root collision. The endpoint gap mismatch motivates the test but does not certify failure.",
    "compute": "Enumerate ordered mask pairs modulo simultaneous GL(3,2), starting at r=9 and then testing r=11,13. Use the actual column rank and grouped flat inversion to compute each gamma polynomial exactly. Screen by comparing the whole-line Sturm count with its squarefree degree. For any deficit, report r,B,C and π explicitly, recompute H* independently by reduced twisted-kernel inversion, and certify the deficit on H* itself."
  }
}
