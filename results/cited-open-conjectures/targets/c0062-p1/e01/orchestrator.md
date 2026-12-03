{
  "action": "team",
  "reason": "Start with three complementary exact tests: a bounded search in the full basis, a large-k test with a provable cutoff, and a two-variable search that reaches much larger partitions.",
  "hypothesis": {
    "idea": "A negative coefficient may occur for a small partition, in the first nonzero q-layer of an off-diagonal coefficient, or already for a two-row shape with a large row gap.",
    "why": "Write F(q,t) for the coefficient of P_mu(t) in J_lambda(q,t)/(1-t)^n. If its first nonzero q-power is q^r, then for every k>b, [t^(kr+b)]F(t^k,t) equals [q^r t^b]F(q,t): higher q-layers cannot contribute. Separately, setting all but two variables to zero preserves every coefficient indexed by a partition of length at most two, since longer Hall–Littlewood functions vanish.",
    "compute": "1. For n<=10 and k=1,...,6, construct monic Macdonald P by dominance-triangular orthogonalization using power-sum norms z_rho times product_i (1-t^(k*rho_i))/(1-t^rho_i). Multiply by the integral-form factor product_s (1-t^(k*a(s)+l(s)+1)), convert to Hall–Littlewood P, and divide by (1-t)^n. 2. At generic q, extract the first nonzero q-layer of off-diagonal F and test its t-series for a negative coefficient; verify any hit directly at k=b+1. 3. Use the two-variable Macdonald and Hall–Littlewood formulas to scan larger two-row shapes by row gap. For any hit, return (lambda,mu,k,d) and independently recompute the exact negative coefficient of t^d."
  }
}
