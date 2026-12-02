{
  "action": "deepen",
  "reason": "The rank-three dual search exploited additivity over long lines. Split matroids admit a similar exact reduction at variable rank, with overlapping constraints of different ranks. This makes it cheap to search many actual matroids rather than formal polynomial mixtures.",
  "hypothesis": {
    "idea": "Search split matroids on [n] whose independent sets satisfy |I|≤r and |I∩H_i|≤c_i. Use 1≤c_i<min(r,|H_i|), n−|H_i|≥r−c_i, and |H_i∩H_j|≤c_i+c_j−r. Prioritize unequal caps and overlapping supports near the intersection bound.",
    "why": "Relative to U_{r,n}, constraint i can change the rank or flat status of a proper flat candidate F only in the region |F∩H_i|≥c_i, |F\\H_i|<r−c_i. No inclusion chain meets two such regions: if F is in region i and F⊆F′, then |F′\\H_j|≥c_i−|H_i∩H_j|≥r−c_j. Consequently each rank-selected flag count changes additively, and so does the gamma polynomial: G=G_U+Σ_i(G_{c_i,|H_i|}−G_U), where each summand needs only a single-constraint computation.",
    "compute": "Precompute the single-constraint table by incidence inversion grouped by counts inside and outside the support. Start at ranks 9, 11 and 13 with 2r≤n≤6r. Build explicit support packings, scoring additions, deletions and replacements by the smallest relative gap between adjacent negative gamma roots; use exact squarefree Sturm counts to detect failure. For any hit, publish the supports and independently recompute H* from the full flat lattice using rank(F)=min(r,|F|,min_i(c_i+|F\\H_i|)). Require an exact root-count deficit before declaring a counterexample."
  }
}
