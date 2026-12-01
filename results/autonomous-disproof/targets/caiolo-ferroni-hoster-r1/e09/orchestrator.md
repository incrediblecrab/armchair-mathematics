{
  "action": "deepen",
  "reason": "Test elementary split matroids with constraints at several ranks. They extend the certified paving case, and their flag counts admit an additive formula that makes it practical to search many explicit matroids rather than sample a few.",
  "hypothesis": {
    "idea": "On [n], take as bases the r-subsets B satisfying |B∩H_i|≤k_i for every i, with |H_i∩H_j|≤k_i+k_j−r for i≠j. Search for a root collision caused by combining constraints with different capacities, even when each capacity alone preserves real-rootedness.",
    "why": "The region where constraint i can change rank or flatness from U_{r,n} is A_i={S: |S∩H_i|≥k_i and |S∖H_i|<r−k_i}. If S∈A_i and S⊆T, then |T∖H_j|≥k_i−|H_i∩H_j|≥r−k_j for j≠i. Thus a subset chain meets at most one affected region. Expanding the defining incidence inverse over flat chains gives H*=H*_uniform+Σ_i(H*_{single i}−H*_uniform), with each correction depending only on (n,r,|H_i|,k_i).",
    "compute": "Tabulate exact single-constraint corrections by the two-block flat recurrence. For ranks 9–24, search compatible packings of actual subsets using cyclic orbits and individual blocks, favoring mixed capacities whose corrections have opposing signs at the known separators. Use separator misses only to prioritize exact Sturm counts. For any failure, publish n, r and the blocks with capacities, recompute H* independently from the flats, and certify that its square-free part has fewer distinct nonpositive real roots than its degree."
  }
}
