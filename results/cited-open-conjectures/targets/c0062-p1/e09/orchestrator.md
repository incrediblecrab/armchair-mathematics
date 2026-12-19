{
  "action": "team",
  "reason": "The degree-15 search closed every two-row source for all k. Three-row sources are the next untested block. A dual Cauchy extraction also makes it possible to test much taller sources without increasing the number of variables.",
  "hypothesis": {
    "idea": "Test two complementary blocks: exactly three source rows at degree 15, and source width three at degree 24. Separately, determine whether width two can be excluded for every degree.",
    "why": "The ordinary Cauchy kernel restricts source length; the dual kernel restricts source width. In the latter, ωQ′_μ(Y;t) = Σ_λ (A_λμ(q,t)/c_λ(q,t)) P_{λ′}(Y;t,q), where J_λ = c_λ P_λ. Thus three variables retain every source of width at most three, and dominance ensures that no relevant target has greater width.",
    "compute": "1. Use three-variable monomial triangularity to extract all 19 new degree-15 sources against all 176 targets. Reuse the known two-row coefficients and apply the all-k chamber test. 2. Independently use the dual identity at degree 24 for every width-three source, first at k=2,3,5,11. Multiply each extracted entry by c_λ(t^k,t)/(1−t)^24 before testing signs. 3. In two dual variables, apply the continuous q-ultraspherical connection formula to expand P_{μ′}(Y;t,0) in P_{λ′}(Y;t,t^k); test whether the normalized hook factor cancels the denominators to a manifestly nonnegative formula for arbitrary width-two sources. For any negative coefficient, record λ,μ,k,d and verify it by direct Hall–Littlewood conversion."
  }
}
