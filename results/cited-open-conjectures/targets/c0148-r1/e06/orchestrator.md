{
  "action": "team",
  "reason": "Size 13 is the first open degree, but a size sweep alone misses two targeted tests: longer Schur shapes omitted by the earlier three-variable extraction, and partitions with several simultaneous resonances.",
  "hypothesis": {
    "idea": "Test three possibilities in parallel: a first failure at size 13; a failure at length at least four for the two-row family; or a failure below a three-row shape whose entire first column is resonant.",
    "why": "The two-row cases (10,5) at m=4 and (12,6) at m=5 were tested only for Schur shapes of length at most three. In the family (3m+1,2m+1,m+1), all three first-column cells satisfy arm=m(leg+1), so the leading coefficient vanishes but the lower coefficients remain to be tested.",
    "compute": "1. Sweep all unresolved size-13 shapes at m=1,2,3, prioritizing (5,4,3,1) at m=1 and (7,4,2) at m=2. 2. Test every Schur shape for (10,5) at m=4 and (12,6) at m=5. 3. Test (7,5,3) at m=2 and (10,7,4) at m=3. For the two- and three-row searches, invert generic Macdonald Pieri expansions into products of one-row Q functions; Cauchy gives [s_λ]∏Q_(r_i) as [∏z_i^r_i]s_λ[(Σz_i)(1−t)/(1−q)], with no length restriction on λ. Cancel before setting t=q^(−m). Independently verify any negative [q^d s_λ]F_m using (2.5), Vandermonde extraction in at least ℓ(λ) variables, and exact division."
  }
}
