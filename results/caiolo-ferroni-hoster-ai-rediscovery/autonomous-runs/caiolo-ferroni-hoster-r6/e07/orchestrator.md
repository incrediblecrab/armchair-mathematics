{
  "action": "deepen",
  "reason": "At the closest measured root pair, shifting a thin point changed the ratio by less than 2×10⁻¹⁰. Cutting a full fiber in half changes a fixed fraction of its points at every dimension, yet costs only one extra quotient bit in the exact recurrence.",
  "hypothesis": {
    "idea": "Start from S={4,5,6,7,8,9,10} and T={1,11,14,15} in the four-bit encoding. Fix a nonzero linear form ℓ on D=F₂ᵈ. Independently over each s∈S, retain either the full fiber, the half with ℓ(v)=0, or the half with ℓ(v)=1. Keep at least one full and one half fiber, and retain only (0,t) over each t∈T.",
    "why": "This tests whether unequal densities among the large fibers can drive two Γ-roots off the real axis. Keeping one full fiber preserves rank d+4, so each pattern has a same-rank uncut control.",
    "compute": "Split off ker ℓ. In the five-bit quotient, a full choice gives thick fibers at both (0,s) and (1,s), a half choice gives just one, and (0,t) stays thin. Test inequivalent patterns at d=12,16,20,24 with the mixed-fiber recurrence. Compare the exact negative Sturm count with the square-free degree of Γ, checking Γ(0) separately. For any deficit not explained by a zero root, report d and the seven fiber choices, recompute Γ independently from flags, and give the exact Sturm certificate."
  }
}
