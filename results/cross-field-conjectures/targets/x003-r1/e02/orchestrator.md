{
  "action": "deepen",
  "reason": "Search all lattice shapes, not another perturbation family. A size-reduced Korkine–Zolotarev basis gives a uniform list of just 49 labels per side that detects every possible strict counterexample.",
  "hypothesis": {
    "idea": "Look for real matrices B,Y with BᵀY=I, max|Bᵢⱼ|≤4/5 and max|Yᵢⱼ|≤8/3 such that ‖Bm‖₁>1 and ‖Ym‖₁>3 for every primitive m in {−2,−1,0,1,2}³ up to sign. This finite feasibility problem is equivalent to a strict violation.",
    "why": "Any violator can be scaled so both inequalities are strict. Take a size-reduced KZ basis B in the original coordinate axes. Its Gram–Schmidt lengths satisfy h₁>1/√3, h₃<1/√3 (the last reciprocal vector has Euclidean length 1/h₃), and hᵢ₊₁≥√3 hᵢ/2 by projected shortestness and size reduction. Substitution in the triangular basis and its inverse transpose bounds every column norm of B by 4/(3√3) and of Y by √7, implying the stated entry bounds. Conversely, if v=Bm has ‖v‖₁≤1, then m=Yᵀv has ‖m‖∞≤8/3; if w=Ym has ‖w‖₁≤3, then m=Bᵀw has ‖m‖∞≤12/5. Thus neither side can hide a shorter vector outside the list, and nonprimitive labels need not be checked.",
    "compute": "Maximize a common margin t with ‖Bm‖₁≥1+t and ‖Ym‖₁≥3+t on the 49 labels. Use independent starts across the bounded domain; retain ambient orientation rather than rotating B to triangular form. For any positive margin, rationalize B, recompute Y exactly as B⁻ᵀ, and verify the entry bounds and all 98 inequalities in rational arithmetic. If numerical optima stall at zero, target unresolved cells with interval branch-and-bound; a numerical zero is not a proof."
  }
}
