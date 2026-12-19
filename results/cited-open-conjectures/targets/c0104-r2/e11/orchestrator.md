{
  "action": "deepen",
  "reason": "No counterexample is known. The bordered search reached rank 20 with consecutive tails, while the large-gap search with both tails gapped stopped at rank five. Test the first three admissible x-layers where these regimes meet: an exact rank-one identity makes every border split cheap to check.",
  "hypothesis": {
    "idea": "Target [x^(r+1)] in bordered minors with large gaps at different positions in the two tails. This is the first layer beyond the leading determinant and its first-order correction.",
    "why": "Write I=(0,p+L_k), J=(0,q+M_k), and s=p+q. Set A_kl=P_(s+L_k+M_l)/x, u_k=P_(p+L_k)/x, and v_l=P_(q+M_l)/x. Since P_0=1, the Schur complement gives H=x^(r−1)(det A−x vᵀ adj(A)u). At fixed s, changing p changes the signed border correction but not A.",
    "compute": "Use r=8,12,16,24; k=0,…,r−2; L_k=k+r·1_{3k≥r−1}; M_k=k+2r·1_{3k≥2(r−1)}. For s=2,r,2r test every p=1,…,s−1 with q=s−p. Set a=1,b=z and compute det A modulo x³ and adj(A) modulo x² exactly. Scan every z-coefficient at x-exponents t=r−1,r,r+1. For any negative [x^t z^v], report I,J and independently recompute [x^t a^(D−t−v)b^v] from the original determinant, where D=ΣI+ΣJ."
  }
}
