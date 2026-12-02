{
  "action": "deepen",
  "reason": "Search bipartite distance-regular graphs through their halved graphs rather than their antipodal quotients. This includes graphs that are not antipodal, and each realized half gives a finite list of candidate intersection arrays with an exact score test.",
  "hypothesis": {
    "idea": "A bipartite incidence graph may have an interior winner at an odd distance that is invisible in its halved graph. Prioritize realized halves whose last two scores are close, but test every reconstructed array of diameter at least five.",
    "why": "If the half has adjacency matrix H and the incidence graph has valency k, then A² restricted to one part is kI+c₂H. Thus θ₁=√(k+c₂η₁), where η₁ is the half's second eigenvalue, and u₂ⱼ(θ₁)=uⱼ(η₁) for the respective graphs. Even-distance scores therefore have exactly the half's ordering; the odd distances require a separate comparison.",
    "compute": "For each catalogued realized half with valency K and array (Bⱼ,Cⱼ), enumerate k with 2≤k≤a₁(half)+2 and integral c₂=k(k−1)/K in [1,k]. The bound holds because each incidence neighborhood is a k-clique in the half. Reconstruct layers using c₂Bⱼ=b₂ⱼ b₂ⱼ₊₁, c₂Cⱼ=c₂ⱼ c₂ⱼ₋₁, and bᵢ+cᵢ=k; test both possible diameter parities. Use the cosine recurrence to certify D(i,d−1)>0 and D(i,d)>0 at the same interior index. For any survivor, require an explicit incidence structure and verify its intersection array: existence of the half alone does not establish existence of the graph."
  }
}
