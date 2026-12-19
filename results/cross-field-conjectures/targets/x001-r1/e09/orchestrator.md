{
  "action": "deepen",
  "reason": "The split-clique tests used fixed coefficients. A weighted, signed version lets an LP choose the coefficients while retaining an exact classical bound, even with dozens of auxiliary settings. It can test finite tilts directly rather than extrapolating from rank-one curvature.",
  "hypothesis": {
    "idea": "Search for a symmetric core matrix R that is nonnegative on every ternary vector d∈{−1,0,1}^k but has a negative eigenvalue. Use R as the core of M. For each i<j and ε∈{±1}, add an auxiliary column wᵋᵢⱼ(eᵢ−εeⱼ) and its transpose as an auxiliary row, with zero auxiliary–auxiliary block. Require wᵋᵢⱼ≥0 and Rᵢⱼ=w⁺ᵢⱼ−w⁻ᵢⱼ.",
    "why": "For fixed core signs s,t, optimizing all auxiliary signs gives exactly B−(s−t)ᵀR(s−t)/2, where B=tr(R)+2Σᵢ<ⱼ(w⁺ᵢⱼ+w⁻ᵢⱼ). This follows from |sᵢ−εsⱼ|=1−εsᵢsⱼ. Since (s−t)/2 is ternary and s=t attains B, β_C=B. The ternary constraint is weaker than positive semidefiniteness; keeping that distinction gives the search freedom absent from a uniform clique.",
    "compute": "Start with k=5–9 and B=1. For fixed rational unit core vectors uᵢ,vᵢ and rational diagonal W with ‖W‖F=1, maximize ΣᵢⱼRᵢⱼuᵢᵀWvⱼ + Σᵢ<ⱼ,ε wᵋᵢⱼ(‖Wᵀ(uᵢ−εuⱼ)‖₂+‖W(vᵢ−εvⱼ)‖₂) by LP under all ternary constraints. This is the exact projection after aligning the auxiliary vectors. Test unequal Alice/Bob configurations, including near-axis rank-three settings, and reoptimize settings at promising LP vertices. For a strict excess, recover the rational vertex, check every ternary inequality exactly, give the normalized auxiliary vectors explicitly (any unit vector for a zero argument), and compute ‖UᵀMV‖F² exactly against B²."
  }
}
