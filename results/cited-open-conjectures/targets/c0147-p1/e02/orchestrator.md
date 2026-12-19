{
  "action": "extremes",
  "reason": "The k=2 boundary search found leading coefficients as small as 1, but tested only three-row sources with equal deficits at both dominance cuts. Varying the deficits independently tests whether several near-cancellations can produce a negative coefficient.",
  "hypothesis": {
    "idea": "Fix k=2. For h=4,5,... take λ=(2h,2h−1,...,1) and βᵢ=λ₂ᵢ₋₁+λ₂ᵢ. Set c₀=cₕ=0 and μᵢ=βᵢ+cᵢ₋₁−cᵢ, testing every pattern c₁,...,cₕ₋₁ in {0,1,2}. Prioritize adjacent unequal nonzero deficits.",
    "why": "β is the maximal weight of s_λ[(1+q)Y] in h variables, and its ith partial sum exceeds that of μ by exactly cᵢ. Thus the rank can grow while every required dominance interval stays narrow: at most 3^(h−1) weights are needed for all patterns combined.",
    "compute": "For each h, compute the near-maximal monomial coefficients by SSYT branching, pruning branches that cannot reach the target weights. Use one descending Macdonald elimination for all patterns. Multiply each resulting P_μ coefficient by ∏_{c∈μ}[arm(c)+1+2leg(c)]_q and inspect every coefficient through the midpoint, not just the leading one. Independently verify any negative coefficient using (2.1), (1.1), and Schur conversion before reporting it."
  }
}
