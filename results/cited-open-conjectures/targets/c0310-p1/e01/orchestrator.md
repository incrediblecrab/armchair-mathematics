{
  "action": "team",
  "reason": "Start with three complementary exact tests: enumerate all minors of orders 2–5 with indices in 0–8, including nonprincipal ones; test larger contiguous and single-gap minors; and probe higher orders by computing just the first few coefficients in b. At a=1, b=0 the moments are n!, providing a check on the constant terms.",
  "hypothesis": {
    "idea": "A negative coefficient may occur in a nonprincipal minor or at an order beyond small exhaustive searches.",
    "why": "Every minor is homogeneous of degree D=sum(I)+sum(J), so setting a=1 preserves every coefficient. Symmetry under a and b also makes coefficients k and D-k equal.",
    "compute": "Use q_m(t)=product_{h=1}^m(h+(m+1-h)t). Compute det[q_{i+j}(t)] over the integers; for the higher-order edge search, work modulo t^5. For any negative coefficient, record I,J,k and independently recompute the exact integer [t^k], which certifies [a^(D-k)b^k] in the original minor."
  }
}
