{
  "action": "extremes",
  "reason": "The restart estimate makes divergence of the time integral of W² necessary for finite-time breakdown. Test whether that divergence requires concentration at arbitrarily high frequencies, even for large initial data.",
  "direction": "bound",
  "hypothesis": {
    "idea": "With the Fourier normalization in the log, prove that a finite maximal time T requires limsup as t approaches T of ∫_{|ξ|>R} |v̂(ξ,t)|/|ξ| dξ ≥ ν for every fixed R > 0.",
    "why": "Bounded energy controls W below R. Above R, Cauchy–Schwarz bounds the square of the Fourier L¹ norm by the critical tail times the viscous dissipation in the Fourier estimate. A tail strictly below ν leaves room to absorb this term.",
    "compute": "Set X=∫|v̂|/|ξ|, Y=∫|ξ||v̂|, and H_R=∫_{|ξ|>R}|v̂|/|ξ|. Justify X′+νY≤W²+∫|f̂|/|ξ| in integrated form on the smooth branch. Prove W≤vol(B_R)^(1/2)‖v̂‖₂+√(H_R Y). If H_R≤ν−δ near T, use Young’s inequality with slack smaller than δ to absorb Y, integrate, and contradict the restart lower bound. Formalize the split and absorption as Lean lemmas; do not assume energy alone makes H_R small."
  }
}
