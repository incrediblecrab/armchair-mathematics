{
  "action": "deepen",
  "reason": "Rank three is the first untested rank where a path can choose its upper and lower branches independently around a central frequency. An exact transfer can test several full periods without enumerating partitions individually.",
  "hypothesis": {
    "idea": "Test whether unequal endpoint and interior labels cause a delayed failure of Euler-exponent periodicity. Start with (2,2,1,1) and (2,1,2,1): both have modulus 18, but the larger interior label is adjacent to a different endpoint.",
    "why": "These cases break both boundary symmetries while keeping the level small. Unlike the balanced cap tests, they probe whether the placement of boundary slack matters beyond the first period.",
    "compute": "Write A_t,C_t,E_t for rows 1,3,5 at size 2t and B_t,D_t for rows 2,4 at size 2t+1. Set (A_0,C_0,E_0)=(k_0,0,k_3). Define U_t=B_t+max(A_t,A_{t+1}) and V_t=D_t+max(E_t,E_{t+1}), with U_{-1}=k_0+k_1 and V_{-1}=k_2+k_3. The exact maximum load through C_t is C_t+max(U_{t-1},U_t)+max(V_{t-1},V_t), since the two branches can be chosen independently. Transfer on (A_t,E_t,U_{t-1},V_{t-1}), retaining loads at most k and weighting only positive-size cells. Count through weight 90 for the two seeds, then through 5M for all rank-three boundaries of levels 3–6 up to reversal. Recover Euler exponents from the counts before comparing to the product. Report the first exact coefficient mismatch with the displayed RHS and, separately, the first pair e_r != e_{r+M} if one exists; only the latter refutes Primc's periodicity claim."
  }
}
