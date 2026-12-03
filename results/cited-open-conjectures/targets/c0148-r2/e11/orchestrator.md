{
  "action": "deepen",
  "reason": "Three-column packed sources allow exceptional vertical pairs to share a cell, so the one-edge twin cancellation cannot be applied independently. Yet every possible Schur target also has width at most three: only quadratically many targets need checking at each size, with no row cutoff.",
  "hypothesis": {
    "idea": "At h=1, test ρ=(3^m,2^(m+1),1) for m≥3, whose transpose has row lengths (2m+2,2m+1,m) from bottom to top.",
    "why": "In each column 1≤j≤m−2, the top and middle cells have e=arm−leg equal to m−j and 2m−j, respectively. Both are at least two, and their exceptional vertical pairs share the middle cell. The first test is already at size 18; increasing m lengthens the overlap while keeping the target width fixed.",
    "compute": "Start at m=3 and ascend through m=12 using the exact packed recurrence for every λ dominated by ρ. At h=1, conjugate both skew shapes in K using s_{α/β}[−X]=(−1)^(|α|−|β|)s_{α′/β′}[X]: the signs cancel and both Jacobi–Trudi determinants have order at most three. Scan actual coefficients through floor(D/2), using reciprocity for the rest. Independently recompute any negative entry from (1.1) before reporting (ρ,k,λ,d,value); if none occurs, report the verified range."
  }
}
