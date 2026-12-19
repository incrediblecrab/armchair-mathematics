{
  "action": "deepen",
  "reason": "The smallest reported gap comes from moving a leaf between sibling parents. Rather than extrapolate that gap, test a single comparison that could settle every last-level arrangement at every height.",
  "hypothesis": {
    "idea": "For a full core K of depth h, attaching a fixed number of leaves to its bottom level P minimizes the distance spectral radius when the leaves fill consecutive slots.",
    "why": "Eliminating the core gives an exact matrix indexed by attachment sites. Its entries depend only on the depth of the sites’ lowest common ancestor. If the effective interaction increases with separation, a bottom-up concavity argument can favor packing at every branch, not just between two siblings.",
    "compute": "Let k_p be the leaf count at p, M=diag(k_p), and z=ρ(C) for the consecutively filled tree with at least one added leaf. Set V[:,p]=D_K[:,p]+1 and B=D_K[P,P]+2J+Vᵀ(zI−D_K)⁻¹V, where J is all ones. By Schur complementation, a rival beats C exactly when λ_max(M^(1/2) B M^(1/2))<z+2. Derive the ancestor-depth coefficients of B and test whether B=bJ−Σ_U c_U 1_U1_Uᵀ with c_U≥0 for descendant blocks U. If so, eliminate blocks bottom-up: a block penalty c transforms a summed response s into s/(1+cs). Prove that consecutive filling minimizes the root response under 0≤k_p≤Δ−1. If a coefficient or packing comparison fails, test the resulting occupancy vectors with the exact eigenvalue criterion; a failed proof step alone is not a counterexample."
  }
}
