{
  "action": "deepen",
  "reason": "The six surviving 28-edge cores have no spectral crossing. Test whether any can support a local maximum above 4/9: varying the weights and the PSD witness together gives a second-order constraint that the reported first-order tests did not impose.",
  "hypothesis": {
    "idea": "At an interior weight maximum, set W=diag(w), T_ij=w_i w_j A_ij H_ij/p, and use X from the log. Then the block matrix [[wwᵀ+X−2T, 2X−2T], [2X−2T, 2W+4X−2T]] must be PSD.",
    "why": "Perturb the masses to w_i(1+t z_i) and the optimal Gram witness to DHD, where D_ii=1+t y_i. The variational lower bound from this witness cannot exceed p times the squared total mass at a local maximum. Using T1=X1=w, the quadratic coefficient of that gap, divided by p, is (wᵀz)²+(z+2y)ᵀX(z+2y)+2yᵀWy−2(z+y)ᵀT(z+y). It must be nonnegative for every z,y, giving the stated matrix without differentiating eigenvectors.",
    "compute": "Add the block constraint to the stationary and rewiring lift for ID 12608878368396, then the other five 28-edge survivors. A rational negative direction (z,y) gives a linear cut in the lifted variables wwᵀ,X,T,W. Require an exact infeasibility certificate for exclusion; a feasible relaxation is not a counterexample. If it yields promising weights, test integer blow-ups and require an exact lower witness above 4/9."
  }
}
