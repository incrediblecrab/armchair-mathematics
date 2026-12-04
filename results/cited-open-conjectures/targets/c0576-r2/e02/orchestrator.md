{
  "action": "deepen",
  "reason": "In rank four, gaps zero and one are excluded exactly. At gap two, the leading term in the Euler score has an explicit packing interpretation. This gives a way to test whether the flag inequalities that defeated the near misses always prevent a negative score.",
  "hypothesis": {
    "idea": "For a heaviest plane T of weight h≥1 with a=h+2, the packing slack inside T pays the two correction terms in the gap-two identity whenever V>0.",
    "why": "After simplification, the interval [∅,T] gives point masses w_p≥0 totaling h with w(L)≥c_L. Each [p,T] gives Σ_{L∋p}c_L≤h, summing over lines in T. Set t_L=max(c_L−1,0). Then 2[binom(h,2)−Σ_L binom(c_L,2)] equals Σ_p w_p[h−1−Σ_{L∋p}t_L]+Σ_L[w(L)−c_L]t_L. Every summand is nonnegative. The problem is to bound the corrections by this explicit slack, not merely to prove the leading term is positive.",
    "compute": "Use the empty, point, and line flag inequalities to charge the e_H=2 corrections and the exterior c_K=2 corrections against that slack, retaining favorable exterior terms. In parallel with the symbolic bound, test its sharp cases on F₇* with all 21 pair weights independent and h≤10, pruning by symmetry and exact interval feasibility. A failed charge is not a counterexample: retain only an integral assignment with V>0, Q<0, rational witnesses for every interval, and an independent K-ring Euler calculation."
  }
}
