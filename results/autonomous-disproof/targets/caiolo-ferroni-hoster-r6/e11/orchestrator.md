{
  "action": "deepen",
  "reason": "The paving proof gives a new direction: duals of paving matroids need not be paving, but their exceptional circuits still satisfy a packing inequality. Test whether that inequality gives a common interlacer before searching individual matroids.",
  "hypothesis": {
    "idea": "For fixed rank r and ground-set size n, the Γ-polynomials of copaving matroids admit common negative root separators.",
    "why": "Put k=n−r≥2. The exceptional circuits C are complements of hyperplanes of size at least k in the paving dual, so |C∪D|≥r+2 for distinct circuits. This makes their corrections to uniform flag counts additive: a chain of uniform proper flats can be lost to at most one circuit, and a chain containing a new dependent flat identifies its unique responsible circuit.",
    "compute": "Let G be Γ for U_{r,n}, and D_c be Γ−G for the rank-r truncation of U_{c−1,c} ⊕ U_{n−c,n−c}. Derive Γ=G+Σ_c m_c D_c by flag counting. Since Σ_c m_c binom(n−c,k−1)≤binom(n,k−1), test G and the rational endpoints G+[binom(n,k−1)/binom(n−c,k−1)]D_c for common separators, starting at r=5,…,20 and k=2,…,8. An incompatible endpoint is not a counterexample: use it to target explicit circuit families satisfying the union bound. Certify any failure from the listed circuits by independent K⁻¹V computation and an exact square-free Sturm count."
  }
}
