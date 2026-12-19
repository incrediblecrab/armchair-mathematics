{
  "action": "deepen",
  "reason": "Search bipartite graphs by their halved graphs rather than their antipodal folds. This needs neither antipodality nor a Q-polynomial ordering. A last-step drop in a halved graph is especially useful: for a parent of even diameter d, it gives R_{d−2}>R_d exactly, leaving only R_{d−1} to beat.",
  "hypothesis": {
    "idea": "A realized distance-regular graph H may be one part of a bipartite distance-regular graph whose interior score beats both endpoints. Test this by reconstructing possible parent arrays before searching for a graph.",
    "why": "If H has valency K and the parent has valency k, its incidence matrix satisfies BBᵀ=kI+c₂A_H, with c₂=k(k−1)/K. Thus the parent's second eigenvalue is θ₁=√(k+c₂η₁), where η₁ is H's second eigenvalue, and u_{2j}(θ₁)=u_j^H(η₁). All even-distance scores are therefore the same positive multiple of H's scores.",
    "compute": "For each catalogued H of diameter at least 2, enumerate k with integral c₂ and kI+c₂A_H positive semidefinite. Reconstruct the parent using b_i+c_i=k, b_{2j}b_{2j+1}=c₂b_j^H, and c_{2j−1}c_{2j}=c₂c_j^H. Test every eligible score exactly, including odd distances; do not require a drop in H as a filter. Only for a strict reversal, seek a square 0–1 incidence matrix B with the stated Gram matrix, then verify distance-regularity of its bipartite graph and certify the two strict endpoint comparisons. A reconstructed array alone is not a witness."
  }
}
