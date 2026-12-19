{
  "action": "deepen",
  "reason": "Test odd n with p=q=t. The product benchmark always leaves at least one coordinate free by parity. A nonproduct family can use that coordinate: its 0-slice needs only t−1 common zeros, and its 1-slice needs only t−1 common ones. The two-prefix exclusion at n=30 does not test this mechanism.",
  "hypothesis": {
    "idea": "On n=2m+1 coordinates, let z be the extra bit and let τ swap two m-coordinate halves. Use a family A in the z=0 slice and the complements of τ(A) in the z=1 slice, taking complements within the 2m base coordinates. Seek 2|A| above the global product maximum M.",
    "why": "Within A it suffices to have t common ones and t−1 common zeros; the other slice then works by symmetry. Across slices the exact requirements for F,G in A are |F∖τ(G)|≥t and |τ(G)∖F|≥t. This reduces the search to one slice without requiring it to be a product or a single layer per rank.",
    "compute": "Start at (m,t)=(14,2), then sweep 2≤t≤6 and t≤m≤18 with m≡t mod 2. Split each half into corresponding blocks of sizes d,m−d for 1≤d≤⌊m/2⌋. Select arbitrary whole profiles of A. For block sizes b and profiles u,v, require Σ(uᵢ+vᵢ−bᵢ)₊≥t and Σ(bᵢ−uᵢ−vᵢ)₊≥t−1. For w=τ(v), also require Σ(uᵢ−wᵢ)₊≥t and Σ(wᵢ−uᵢ)₊≥t, including self-pairs; x₊=max(x,0). Solve weighted-clique feasibility at weight ⌊M/2⌋+1 using profile weights ∏binom(bᵢ,uᵢ) and M from the global benchmark. For any hit, output the retained profiles and independently recompute all four minima, the doubled weight, and M exactly."
  }
}
