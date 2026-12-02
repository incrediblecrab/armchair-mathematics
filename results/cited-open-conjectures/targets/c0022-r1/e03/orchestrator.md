{
  "action": "extremes",
  "reason": "The Golay double suggests a specific regime: in an antipodal graph, a sharp cosine drop near the start reappears near the end. Increasing the diameter makes that reflected drop more likely to outweigh the squared-distance advantage of both endpoints. This mechanism does not require bipartiteness.",
  "hypothesis": {
    "idea": "Search realized antipodal distance-regular graphs by comparing the diameter with the first few cosine drops. Prioritize nonbipartite twofold covers, which were not covered by the bipartite exclusion.",
    "why": "For antipodal fiber size r and s<d/2, the θ₁ cosines satisfy u_{d−s}=−u_s/(r−1): the θ₁ eigenspace sums to zero on each fiber, whose distance profile here is one vertex at s and r−1 at d−s. Thus d−s beats both endpoints exactly when r(d−s)²>d²(r−1+u_s) and (d−s)²(r−1+u₁)>(d−1)²(r−1+u_s). Since u_s>0, discard offsets with r(d−s)²≤d²(r−1) before computing any eigenvalues.",
    "compute": "Screen published antipodal cover constructions and parameter families, not just distance unions of the previous parents. Start at s=2, where u₂=(θ₁²−a₁θ₁−k)/(k b₁), then test every remaining unpruned offset s≥3. Use the cover’s own second-largest eigenvalue. For any simultaneous strict hit, identify the explicit graph and independently certify both original D signs from its full intersection array; a feasible array alone is only a lead."
  }
}
