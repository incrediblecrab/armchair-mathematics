{
  "action": "synth",
  "reason": "The fit argument uses one zero at a time, but the same residual satisfies moment constraints at every right-strip zero. Combining them gives a stronger bound without assuming that the fit errors tend to zero. Neither direction of P is settled.",
  "direction": "bound",
  "hypothesis": {
    "idea": "For any finite set S of distinct right-strip zeros and any residue-fit residual g, prove ‖g‖₂² ≥ 1 − ∏_{ρ∈S}|1 − 1/ρ|².",
    "why": "The moment identities make g−1 orthogonal to the span of the kernels x ↦ x^(conj(ρ)−1). Thus g and 1 have the same projection onto that span. The squared distance from 1 to the span is exactly the product in the proposed bound.",
    "compute": "Prove the projection formula first for arbitrary distinct nodes with Re(ρ)>1/2 and ρ≠1. Their Gram matrix is Cauchy, with entries 1/(conj(ρᵢ)+ρⱼ−1); adjoining the node 1 gives a Gram determinant ratio equal to ∏|1−1/ρ|². Then repair the residue Mellin identity and specialize to ζ zeros. A singleton must recover the verified deficit (2 Re(ρ)−1)/|ρ|²; no numerical fit certificate is needed."
  }
}
