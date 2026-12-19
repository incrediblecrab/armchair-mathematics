{
  "action": "team",
  "reason": "A counterexample requires a negative gap between three exact counts at the same n. Start with a full-row search and two independent tail tests that reach beyond it.",
  "hypothesis": {
    "idea": "Test three regimes in parallel: all k for n ≤ 200; fixed small k at larger n; and fixed deficit r = n−k for arbitrarily large n.",
    "why": "The full rows locate the weakest inequalities without assuming where they occur. The two tails admit exact calculations beyond the full-row cutoff; in the fixed-deficit tail, one polynomial can test infinitely many n.",
    "compute": "1. Set D_0=1 and D_k(x)=det[I_{i−j}(2x)] for 1≤i,j≤k. Compute P_{n,k}=(n!)²[x^{2n}](D_k−D_{k−1}) by exact truncated series, and rank interior triples by P_{n,k}²/(P_{n,k−1}P_{n,k+1}). 2. Extend the coefficient test for 2≤k≤8 through n=2000. 3. For 1≤r≤12 and n≥2r+2, use the hook-length formula to sum (f^{(n−s,μ)})² over μ⊢s for s=r−1,r,r+1. Form the gap polynomial and isolate its real roots to test its sign on integers. For any negative gap, report n, k, all three counts, and the exact signed difference."
  }
}
