{
  "action": "deepen",
  "reason": "Search for a fractional packing seed. Earlier searches required disjoint blocks in the seed itself, but composition only needs enough disjoint inner blocks to resolve overlaps separately at each outer coordinate.",
  "direction": "notP",
  "hypothesis": {
    "idea": "Find a table g with g(0)=false, sensitive blocks B at zero, and rational weights α_B ≥ 0 satisfying Σ_{B∋i} α_B ≤ 1 for every coordinate. Target total weight F = Σ_B α_B > max(1,L²), where L is a certified weighted sensitivity bound for g.",
    "why": "Given t disjoint inner witnesses, realize ⌊tα_B⌋ outer witnesses of type B by assigning a fresh inner witness to each occurrence of each coordinate. This gives at least Ft−|supp α| disjoint witnesses after one level. Choose max(1,L²) < γ < F and start with a sufficiently large bottom OR so this recurrence grows by at least γ per level. Squared sensitivity grows by at most a fixed prefactor times L^(2k), yielding ¬P.",
    "compute": "Start with half-integral packings: search for b sensitive block occurrences using each coordinate at most twice, with b > 2L². Prioritize odd cycles of pair blocks, where half-weights beat every disjoint packing, then try overlapping triples. Use SAT for table completion under the weighted edge budgets; certify any hit by its explicit table, packing, and rational weights before formalizing amplification."
  }
}
