{
  "action": "deepen",
  "reason": "The evidence favors the conjecture. The untested band above the edge admits a different exact test: bound each LIS point probability directly, without subtracting two cumulative probabilities close to one.",
  "hypothesis": {
    "idea": "In this band, a second long row is too rare to reverse the curvature of the single-site occupation probabilities.",
    "why": "For the RSK shape λ of a uniform permutation, let X={λ_i−i+1}; then max X=LIS. Set U_j=Pr(j∈X) and L_j=max(0,U_j−Σ_{b>j}Pr(j,b∈X)). The union bound gives L_j≤p_{n,j}≤U_j exactly. Thus L_k²>U_{k−1}U_{k+1} certifies positivity at fixed n.",
    "compute": "For n=1024, then 4096, test every integer k>2√n+6n^(1/6) with (k−1)²≤15n. Extract fixed-n one- and two-site probabilities by applying n![z^n]e^z to the corresponding Poissonized discrete Bessel kernel minors, using sites indexed as in X. Only b≤n−j−1 can coexist with j<b, since λ₁≥b and λ₂≥j+1. Record the weakest certified margin; wherever the bounds overlap, compute G by exact Toda reconstruction rather than inferring its sign."
  }
}
