{
  "action": "deepen",
  "reason": "The two-row family μ=(2m+2,m+1) has three resonant cells at k=−m. Earlier extraction missed Schur targets of length at least four. A two-variable Cauchy calculation can test every such target: the two-variable restriction is on the Macdonald source, not the Schur target.",
  "hypothesis": {
    "idea": "Test μ=(2m+2,m+1), m=4,…,8, for a negative coefficient strictly below the vanishing diagonal. This reaches sizes 15 through 27 without constructing full Macdonald transition matrices.",
    "why": "Put n=3m+3 and b_r=∏_{h=0}^{r−1}(1−tq^h)/(1−q^{h+1}). In two variables, the coefficient of z^j in P_(n−i,i)(1,z) is K_ij=b_(j−i)b_(n−i−j)/b_(n−2i) for i≤j≤m+1. Cancel the last ratio before setting t=q^(−m): since n−i−j≥m+1, every remaining denominator factor 1−tq^h has h>m. Thus the triangular extraction has no specialization poles.",
    "compute": "For each dominated λ of length at least four, form H(z)=s_(λ′)(1,q,…,q^(m−1),z,zq,…,zq^(m−1)). Compute A_j=[z^j]H−Σ_{i<j}K_ij A_i for j=0,…,m+1. By the specialized Macdonald Cauchy identity, the normalized coefficient C_λ is q^(m(m+1)) A_(m+1) times ∏_{c∈μ}(1−q^(arm(c)+1−m leg(c)))/(1−q)^n, with the denominator taken once for the whole product. Expand exactly; independently verify any negative coefficient using (1.1) before reporting μ, k, λ, degree, and value."
  }
}
