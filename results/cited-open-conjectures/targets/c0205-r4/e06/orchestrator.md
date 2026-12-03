{
  "action": "team",
  "reason": "The finite evidence favors the simultaneous-degree conclusion, but does not settle it. Common-head cut disjointness follows from connectivity at every order, so the next searches can use the strongest pruning rule from order 12 without repeating its cut-pair enumeration.",
  "hypothesis": {
    "idea": "Test three unrestricted cases in parallel: (k,n)=(3,13) with r=0; (3,13) with r=1; and (4,11), where the bounds force (r,p,q,ℓ,h)=(0,5,6,4,10) up to reversal and the four light arcs form a matching.",
    "why": "For distinct critical arcs into v with indegree at least k+1, let X₁,X₂ be the source sides of any witness cuts. In H=D−v, f(X)=|N_H⁺(X)| is submodular: it is the closed out-neighborhood size minus |X|. Each f(Xᵢ)≤k−1. If I=X₁∩X₂ is nonempty, it contains no in-neighbor of v, so strong k-connectivity of D gives f(I)≥k. The union U contains only the two designated in-neighbors of v, leaving at least k−1 vertices outside U in H. Strong (k−1)-connectivity of H thus gives f(U)≥k−1. This contradicts submodularity, so X₁ and X₂ must be disjoint. Reversal gives the common-tail rule.",
    "compute": "Cover all 10 profiles with r=0 and all four with r=1 at (3,13), without assuming a light matching unless forced. For each heavy forest, test disjoint witness choices at each endpoint, then solve the surviving choices jointly with the full connectivity constraints. For any candidate, output labeled adjacency, all degree pairs, an exhaustive vertex-deletion connectivity check, and one sole-crossing cut per arc. For exclusions, distinguish proof-checked profiles from unfinished ones."
  }
}
