{
  "action": "deepen",
  "reason": "Two adjacent even-row binomial bisections determine their entire overlap from their reflected pair sums. This makes it possible to test dense profiles without bounding their support or number of cuts.",
  "hypothesis": {
    "idea": "Search for compatible bisections with few nonzero reflected pair sums. A zero pair sum allows opposite signs in either order, so a sparse pair-sum pattern can represent exponentially many sign strings.",
    "why": "Set u_k=(-1)^k(2F(k)-1). For even m, a counterexample at n=m+2 or m+3 requires both windows starting at i=0,1 to satisfy Σ_j C(m,j)u_{i+j}=0. Write e_i=u_{i+m/2} and T_{i,j}=(u_{i+j}+u_{i+m-j})/2 for j<m/2. Each T specifies an equal- or opposite-sign relation. The two windows' reflection edges form one chain on each parity class, anchored by the two center signs. Thus each compatible pair of signatures (e,T) gives exactly one string on 0,…,m+1.",
    "compute": "Enumerate signatures solving 2Σ_j C(m,j)T_j=-e C(m,m/2), with T_j in {-1,0,1}. Use complete enumeration on tractable rows and a two-plus-two meet-in-the-middle search for signatures with at most four nonzero entries on larger rows; prioritize rows beyond the established unrestricted range. Join ordered signature pairs by propagating signs from the centers and rejecting conflicts. Try both one-sign extensions for n=m+2 and all four two-sign extensions for n=m+3. Decode F(k)=(1+(-1)^k u_k)/2, discard constants, and report a hit only with explicit support and all four exact integer moments M_0=M_1=M_2=M_3=0."
  }
}
