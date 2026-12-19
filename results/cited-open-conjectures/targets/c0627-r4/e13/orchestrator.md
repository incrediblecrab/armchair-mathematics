{
  "action": "deepen",
  "reason": "The last round tested particular lifts but left the arbitrary-lift filter open. One computation can test all three remaining packing weights at (q,r,k)=(9,4,4).",
  "hypothesis": {
    "idea": "For W=10,11,12, the guaranteed disjoint reserve blocks force a nine- or 36-term zero sum for every assignment of their divided sums.",
    "why": "At W=12 the reserves supply one of the mass lists (2,2,2,2) or (2,2,2,3). At W=10,11 one can first remove a six and still have at least 29 reserves, so prepend a 2 to each list. Both alternative lists must be tested at each weight.",
    "compute": "Enumerate weighted token caps up to affine equivalence, discarding profiles with 0 in Σ₁₂. For each profile and list, set F(m)=Σ₁₂₋ₘ∪Σ₃₋ₘ. Backtrack over negative divided block sums yᵢ in F₃⁴, rejecting a branch as soon as any nonempty assigned subset I has sum(yᵢ : i∈I) in F(sum(mᵢ : i∈I)). Report exact surviving profile/list counts by W. No survivors would settle this parameter using the earlier exclusions; if any survive, give an explicit token profile, mass list and assignment as a limitation of the filter, not as a counterexample."
  }
}
