{
  "action": "deepen",
  "reason": "The next uniform target, n=10, may follow from n=5 over every field without a search. The proposed identity would also eliminate every half-length n=2m with odd m for which a matching certificate is known.",
  "hypothesis": {
    "idea": "For odd m, take cyclic nonzero weights f with P_f(z)=z^m. Set a_i=f_i f_{i+2}⋯f_{i+m−1} (cyclic indices) and concatenate the pairs (a_i,−a_{i+1}) to form e. Then P_e(z)=z^{2m}.",
    "why": "In the transfer recurrence x_{j+1}=z x_j−e_j x_{j−1}, eliminating odd positions gives x_{2i+2}=z²x_{2i}−(−a_i a_{i+1})x_{2i−2}: the term e_{2i}+e_{2i+1} cancels. Since a_i a_{i+1}=(∏f_j)f_i, the reduced weights are a common nonzero multiple of f. This preserves vanishing of every nonempty matching sum.",
    "compute": "Prove the two monodromies have equal trace over F_q(z), hence polynomially. For m=5 use f=(t,1,−1,t/(t+1),−t(t+2)/(t+1)); check its singleton and two-edge matching sums vanish. Only t=0,−1,−2 are excluded, so every q≥4 admits a parameter. From the ten doubled weights compute h₁=1, hᵢ₊₁=1/(eᵢhᵢ) for i<10, and replay (h,−h) symbolically from the zero edge using (1) at k=16. Check exact return and cyclic nonbacktracking; projection then covers k=15."
  }
}
