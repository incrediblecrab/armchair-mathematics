{
  "action": "deepen",
  "direction": "P",
  "reason": "Neither direction is settled. Pursue a mean-square version of the Báez-Duarte criterion: the diagonal contribution already has the required size, leaving a specific signed arithmetic estimate to prove.",
  "hypothesis": {
    "idea": "Set c_k = Σ_{n≥1} μ(n)n⁻²(1−n⁻²)^k. Target Σ_{K≤k<2K} c_k² ≪_ε K^(−1/2+ε) for every ε>0 and dyadic K.",
    "why": "For P_k(z)=∏_{j=1}^k(1−z/j), this bound and Cauchy–Schwarz give locally uniform convergence of Σ_k c_k P_k(s/2) on Re(s)>1/2. On Re(s)>2, absolute interchange and the binomial series identify the sum with 1/ζ(s). Analytic continuation of its product with ζ would then prove P.",
    "compute": "Truncate n at K: the discarded tail costs at most 1/K per coefficient, hence at most 1/K in block squared norm. Expand the truncated energy with exact kernel W_K(m,n)=Σ_{k=K}^{2K−1}[(1−m⁻²)(1−n⁻²)]^k/(m²n²). First prove the diagonal bound Σ_n W_K(n,n) ≤ K Σ_n(n²+K)⁻² ≪ K⁻¹ᐟ². Then group the off-diagonal terms by gcd(m,n) and seek a uniform upper bound for their signed sum, retaining μ(m)μ(n). That estimate, not finite numerical agreement, is the unresolved step."
  }
}
