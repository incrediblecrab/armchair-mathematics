{
  "action": "team",
  "reason": "Two regimes are already positive: at k=1 the monic Macdonald polynomial is Schur, and for every k the diagonal coefficient is a product of t-integers. Focus the first search on off-diagonal coefficients with k≥2.",
  "hypothesis": {
    "idea": "Test three possible locations for a negative coefficient: small partitions across all shapes, short dominance intervals at larger sizes, and low t-degrees just after the first k-dependent correction.",
    "why": "These tests cover different failure modes. A dominance cover isolates a single subtraction in the basis change. Separately, setting q=t^k makes the first-order q correction visible starting at degree k, before any second-order correction enters at degree 2k.",
    "compute": "1. Over Q(t), expand J_lambda(t^k,t)/(1-t)^n in Hall–Littlewood P(t) for n≤10 and 2≤k≤8. 2. For larger n and dominance covers lambda>mu, compute the normalized diagonal factor times [m_mu](P_lambda(t^k,t)-P_lambda(0,t)); this is exactly the target coefficient on a cover. 3. Expand J_lambda(q,t) to first order in q, convert to P(t), divide by (1-t)^n, and inspect degrees k through 2k-1 after substitution. For any negative entry, record (lambda,mu,k,degree) and recompute the full coefficient independently."
  }
}
