{
  "action": "deepen",
  "reason": "Search by number of transitions rather than occupied weights. Five transitions are the minimum possible for a counterexample, yet they can describe a dense profile. The previous five-weight search tested odd gaps; five transitions require even gaps.",
  "hypothesis": {
    "idea": "A counterexample may be a profile that changes value at exactly five cuts t_0<⋯<t_4, where a cut at t means F(t+1)≠F(t).",
    "why": "Put N=n−1 and G(t)=F(t+1)−F(t). Binomial summation by parts makes the four moment equations equivalent to Σ_t (−1)^t C(N,t)G(t)t^j=0 for j=0,1,2,3. At five cuts the nullspace is spanned by 1/D_i, where D_i=∏_{h≠i}(t_i−t_h). Since both G(t_i) and D_i alternate in sign, the exact criterion is that all cuts have the same parity and C(N,t_i)|D_i| is constant.",
    "compute": "Enumerate all even-gap patterns of span ≤200 up to reversal, solving the binomial ratio equations for both nonnegative margins without a dimension cutoff. Check whether the prior all-span reduction uses odd gaps before applying its cutoff here. For any match, set F(0)=0, toggle after each cut, and report n=N+1, the five cuts, and the four full integer moments of F."
  }
}
