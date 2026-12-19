{
  "action": "deepen",
  "reason": "The linear t-layer was negative in 3,169 cases, but every zero in the tested band had both summands zero. The first untested band, 2k ≤ d < 3k, isolates one new contribution and lets us distinguish genuine cancellation from another support zero.",
  "hypothesis": {
    "idea": "For μ=(3^r,2²,1²), the quadratic t-layer may turn a small positive coefficient negative or produce a negative coefficient where the first two layers vanish.",
    "why": "Writing [s_λ]J_μ/(1−q)^|μ| = A(q)+tB(q)+t²E(q) modulo t³, the exact coefficient in this band is A_d+B_{d−k}+E_{d−2k}. No higher layer can restore positivity.",
    "compute": "For r=2,3,4, compute all dominated λ by Gram–Schmidt from (2.1) modulo (q³⁶,t³). For power-sum index ρ, the t-dependent factor in the norm is 1+m₁t+(binom(m₁+1,2)+m₂)t², with mᵢ=mᵢ(ρ). Apply the full cell product (1.1) to the same precision. Check the previous band as a control, then test every 2≤k≤12 and 2k≤d<3k. For any negative total, record (μ,λ,k,d) and all three summands, and verify it by specializing t=q^k before Gram–Schmidt modulo q^(d+1). If none is negative, distinguish zeros caused by cancellation from zeros with all three summands zero."
  }
}
