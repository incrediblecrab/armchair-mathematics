{
  "action": "deepen",
  "reason": "Target low x-degrees in minors containing P₀. The previous low-degree scans excluded this corner, while the corner scan tested only interior coefficients at rank four. Eliminating P₀ reveals a subtraction that first affects the layer immediately above the minimum x-degree.",
  "hypothesis": {
    "idea": "The corner correction may outweigh the corresponding positive contribution at an off-center coefficient when the row and column gaps grow at different positions.",
    "why": "Set Bₙ=Pₙ(z;t,1)/z for n>0. For lists starting at zero, let Mₘₙ=B_(iₘ+jₙ), uₘ=B_(iₘ), and vₙ=B_(jₙ), omitting the zero indices. Then D/z^(r−1)=det M−z vᵀadj(M)u exactly. Keeping i₁=j₁=1 preserves the smallest corner entries while allowing later gaps to grow independently.",
    "compute": "For r=4,…,9 and m=0,…,r−1, take iₘ=m+N·1_(m≥2) and jₘ=m+E·1_(m≥r−1), with N=1,2,4,8,16 and E=N,N+1,2N. Compute the bordered determinant with first row (1,zvᵀ) and lower block (u,M) modulo z⁷, using division-free exact arithmetic. For ℓ=1,…,6 scan every t-degree p through the symmetry midpoint, not just the center. If negative, verify directly from (8.1) and report I,J and the integer coefficient of x^(r−1+ℓ)a^p b^(ΣI+ΣJ−r+1−ℓ−p)."
  }
}
