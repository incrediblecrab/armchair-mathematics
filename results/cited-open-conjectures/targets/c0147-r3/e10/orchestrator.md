{
  "action": "synth",
  "reason": "The evidence favors positivity but leaves a specific gap: the near-rectangle scan used k=2, while the first-possible-k scan used two rows. Three-row near-rectangles at k=3 combine both tests. Schur shapes of length 7 or 8 vanish at k=2, so the search probes the first specialization where a negative coefficient could occur.",
  "hypothesis": {
    "idea": "Test μ=(m+ν₁,m+ν₂,m) for ν=(2,1) or (3,1), m=6,9,12, against every dominated λ of length 7 or 8 at k=3.",
    "why": "In three variables, P_μ(X)=(x₁x₂x₃)^m P_ν(X). Thus the projection tests two independent row gaps at large size, but the only Macdonald polynomials needed have degree 3 or 4.",
    "compute": "Set A={1,q,q²}, X=(x₁,x₂,x₃), and W=∏_{i≠j}∏_{h=0}²(1−q^h xᵢ/xⱼ). Compute N_θ as the constant term in X of s_θ[AX](x₁x₂x₃)^(−m)P_ν(X⁻¹;q,q³)W. Recover the full coefficient polynomial by exact division C=L N_λ/N_μ, where L=∏_{c∈μ}[arm(c)+3(leg(c)+1)]. Inspect every degree of the quotient, not the signed numerator. Independently recompute any negative [q^d]C from (1.1) and (2.1) before reporting μ, λ, k and d."
  }
}
