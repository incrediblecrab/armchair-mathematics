{
  "action": "team",
  "reason": "The reported all-k certificates rule out every size through 16. Test size 17 for a smallest failure, and use bounded length and bounded width to reach larger sizes without constructing full partition matrices. The evidence favors positivity but does not settle these ranges.",
  "hypothesis": {
    "idea": "Test three places a failure could remain: an unreduced size-17 pair, a larger pair with few rows, or a larger pair with few columns.",
    "why": "In N variables, specialization preserves every transition coefficient whose target has length at most N. This also applies on the dual side: ordinary basis duality followed by ω gives Cλμ(k)=hₖ(λ)[Pλ′(t,tᵏ)]Pμ′(t,0). Thus bounding λ₁ makes the width search exact, not a truncation heuristic.",
    "compute": "1. Exhaust size 17 with the established reductions and row-cancelled all-k certificate. 2. In three variables test all strict pairs with ℓ(μ)≤3 for sizes 18–40 at k=2,3,7,31; in four variables also test λ=(r+3,r,r−3), μ=(r,r,r−3,3) for 6≤r≤12. 3. Use the dual identity in three variables for all strict pairs with λ₁=3 over the same sizes and k, including nonrectangular sources. For any negative coefficient, report (λ,μ,k,d) and its exact integer value, and reproduce it by an independent conversion before declaring a counterexample."
  }
}
