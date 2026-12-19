{
  "action": "deepen",
  "reason": "Rank 4 has only been checked through degree 20 for selected profiles. A diagonal transfer makes it practical to test all low-level boundaries through several periods without storing seven columns of frequencies.",
  "hypothesis": {
    "idea": "Test whether the seven-row path constraints distinguish asymmetric rank-4 profiles from their predicted products at degrees beyond 20.",
    "why": "A path step from row c−1 to row c either preserves t=(i+c−1)/2 or increases it by one. Thus one previous diagonal of maximum path sums suffices for an exact count.",
    "compute": "For n=4 and 1≤k≤5, test every boundary up to reversal through D=3M, M=2k+8. Sweep diagonals t in increasing order and rows c=1,…,7 within each diagonal. At i=2t−c+1, set H_1(t)=f_i^(1) in row 1 and otherwise set H_c(t)=f_i^(c)+max(H_{c−1}(t),H_{c−1}(t−1)), omitting nonexistent predecessors. Fix the prescribed boundary frequencies at i=−1,0 without weighting them; branch on positive-size frequencies with weight q^(i f_i^(c)). Reject H_c(t)>k, truncate above degree D, and force frequencies at i>D to zero until every path touching the support is complete. Compare coefficients with the explicit product and independently check e_r=e_{r+M} for 1≤r≤2M. Recompute any first mismatch with a separate transfer enforcing the literal seven-row paths; report the profile, degree and both exact values, distinguishing a formula mismatch from a periodicity failure."
  }
}
