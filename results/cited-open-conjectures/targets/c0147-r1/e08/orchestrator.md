{
  "action": "deepen",
  "reason": "The evidence favors positivity, but the latest scan varied row length at fixed rank three. A near-rectangular family makes it possible to test four and five rows across all degrees while orthogonalizing against just one partition.",
  "hypothesis": {
    "idea": "Test k=2 and μ=(m+1,m^{r−2},m−1) for r=4,5 and 2≤m≤6, against every dominated λ of length at most 2r.",
    "why": "In r variables the rectangle (m^r) is the only partition strictly dominated by μ that survives. Thus Pμ is an explicit difference of two terms, even as the number of Schur targets grows.",
    "compute": "Set Y=(y₁,…,yᵣ), M=∏yᵢ, E=Σ_{i≠j}yᵢ/yⱼ, Δ=∏_{i≠j}(1−yᵢ/yⱼ)(1−qyᵢ/yⱼ), and c=CT(EΔ)/CT(Δ). Then Pμ(Y)=M^m(E−c). For S=sλ[Y+qY], compute the normalized coefficient as H′μ·CT(S M^(−m)(E−c)Δ)/CT((E−c)²Δ), with H′μ=∏_{cells}[arm+1+2leg]. Reuse the denominator across all targets and check the diagonal against Hμ. If any coefficient is negative, record (μ,λ,2,d) and independently recompute its exact value from (2.1)."
  }
}
