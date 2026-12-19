{
  "action": "deepen",
  "reason": "A first negative coefficient in the unexcluded lower half requires two simultaneous descents. This gives an exact search criterion across the entire remaining range, not just the next box layer.",
  "hypothesis": {
    "idea": "Set a=2m−1, b=3m−1 and S_u(t)=[q^t](1−q)G/[u]_q. Test whether max(S_a(t),S_b(t))≥0 for every 10m+3≤t≤D/2.",
    "why": "Exactly S_a(t)=C(t)−C(t−b) and S_b(t)=C(t)−C(t−a). Both predecessors are above degree 1 in this range. Thus a least unclaimed negative coefficient forces both slopes to be strictly negative; conversely, proving the proposed inequality would settle the conjecture by induction and reciprocity.",
    "compute": "Sweep complete lower halves for consecutive feasible n using exact Gaussian coefficients g(t) and S_u(t)=Δ²g(t)+S_u(t−u), with negative indices zero. Wherever both slopes are negative, compute C(t) exactly: a simultaneous descent is not itself a counterexample. Independently verify any C(t)<0 by truncated expansion of the defining product. If there are no simultaneous descents, report the tested range and the degrees minimizing the larger slope."
  }
}
