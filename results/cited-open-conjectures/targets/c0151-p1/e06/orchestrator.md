{
  "action": "deepen",
  "reason": "The untested weight ratios above 4 on 8–11 cells can be searched without imposing a weight cutoff. A PSD upper certificate has a useful property: its worst case on a bounded weight region has at most three free coordinates on a K₄-free base.",
  "hypothesis": {
    "idea": "Test whether the remaining K₄-free bases on 8–11 cells satisfy (3) over their entire weight simplex, using local PSD upper certificates paired with the existing lower witnesses.",
    "why": "Normalize the weights to sum to 1 and set B=diag(√w)A diag(√w). For any Y⪰0, the squared distance of B to the negative semidefinite cone gives s⁺(B)≤U_Y(w)=Σᵢⱼwᵢwⱼ(Aᵢⱼ+Yᵢⱼ)². Along a weight transfer between nonneighbors i,j, the quadratic coefficient is Yᵢᵢ²+Yⱼⱼ²−2Yᵢⱼ²≥0. Thus on any simplex slice l≤w≤u, a maximizer can be pushed to bounds until the remaining free vertices form a clique. This reduces exact maximization of each fixed certificate to quadratic faces on at most three free vertices.",
    "compute": "Start with 8-cell bases, including nonmaximal edge sets. First try a global Gram certificate with Yᵢᵢ=2/3 and Yᵢⱼ≤−1/3 on edges: then every |Aᵢⱼ+Yᵢⱼ|≤2/3. For survivors, subdivide the normalized simplex, fit rational PSD matrices Y at representative weights, and maximize U_Y exactly by the bound-and-clique rule. Discard a slice only if its maximum is ≤4/9. At unresolved maximizers test rational weights with a PSD lower witness; report a crossing only with explicit integer weights, exact clique number, and a strict rational certificate."
  }
}
