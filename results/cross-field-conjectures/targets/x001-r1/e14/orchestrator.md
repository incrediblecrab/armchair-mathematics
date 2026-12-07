{
  "action": "deepen",
  "reason": "The ternary split-CHSH search is down to three nonjoint matrices. Each attains equality when the copies coincide, so sampling more directions cannot establish a uniform gap. Those exact equality cases can instead shrink a semidefinite certificate search.",
  "hypothesis": {
    "idea": "For each representative M, the slack has a low-degree Gram certificate: 1 − tr(G M H Mᵀ) = ⟨S, G^⊗k ⊗ H^⊗l⟩ with S positive semidefinite, identically for symmetric G,H with unit diagonal.",
    "why": "For actual Alice and Bob Gram matrices the tensor product is positive semidefinite, so the identity proves the bound in every rank. Every tight sign pair (s,t) forces s^⊗k ⊗ t^⊗l into the kernel of S. The Gram matrices obtained by collapsing each triple onto one of two orthogonal vectors likewise force the entire range of their tensor product into that kernel.",
    "compute": "Enumerate the tight sign pairs exactly. Remove the forced kernel, average over each representative’s stabilizer, and match polynomial coefficients after setting the diagonals to one. Try (k,l) = (1,1), (2,1), (1,2), then (2,2). Certify any solution by rational reconstruction, exact coefficient comparison, and an exact PSD check. Certificates for all three exclude the entire ternary split family by convexity; infeasibility at these degrees is not a counterexample."
  }
}
