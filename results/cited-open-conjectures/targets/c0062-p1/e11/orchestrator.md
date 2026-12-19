{
  "action": "deepen",
  "reason": "One three-variable computation can test all 19 three-row sources of size 15 against all 176 targets for every k. Unlike another upper-edge test, it covers every coefficient and reuses the certified two-row block.",
  "hypothesis": {
    "idea": "Search the three-row block for a negative interior coefficient, starting with (7,5,3) → (5,4,3,2,1).",
    "why": "For a source (a,b,c), extract the coefficient of z^c P_(a,b)(x,y;q,t) in the Cauchy identity. Macdonald branching requires an interlacing source λ to satisfy λ₁≥a and λ₂≥b, hence λ₃≤c. Equality forces λ=(a,b,c), with branching coefficient 1. Thus sources with the same third part can be isolated independently, without restricting target length.",
    "compute": "Expand Q_μ[(x+y+z)/(1−q);t] only through z⁵. For c=1,…,5 subtract the known contributions with λ₃<c and multiply each residual by c′_(a,b,c) to recover A_(a,b,c),μ. Apply the finite-k division and large-k chamber tests. If a Newton difference is negative, test actual chamber coefficients; report a counterexample only after independently reproducing an exact negative [t^d]C_λμ(k) by Hall–Littlewood basis conversion."
  }
}
