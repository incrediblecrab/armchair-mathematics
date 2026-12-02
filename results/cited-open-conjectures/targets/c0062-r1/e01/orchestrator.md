{
  "action": "team",
  "reason": "Test three regimes in parallel: small partitions, large partitions of bounded length, and large k. The large-k test can turn a single negative coefficient into an explicit parameter without scanning k.",
  "hypothesis": {
    "idea": "A negative coefficient may occur for a small interior shape, persist in a two- or three-row family, or appear among the first powers of t contributed by q.",
    "why": "Restriction to r variables preserves every coefficient indexed by a partition of length at most r. Independently, if A(q,t) is the P_mu(t) coefficient of J_lambda(q,t)/(1-t)^|lambda| and mu differs from lambda, then A(0,t)=0. Thus for 0 <= j < k, [t^(k+j)]A(t^k,t) = [q t^j]A(q,t).",
    "compute": "1. Sweep all partition pairs in increasing size for k=2,3,4,5 using exact Macdonald Gram–Schmidt and Hall–Littlewood basis conversion; use k=1 as a Schur/Kostka–Foulkes control. 2. Use finite-variable branching to extend the search in ranks 2 and 3 beyond the full sweep. 3. Compute the linear-in-q off-diagonal coefficients and scan their t-series for a negative term at degree j; if found, take k=j+1. Recompute any hit independently and record lambda, mu, k, the t-degree, and its exact coefficient."
  }
}
