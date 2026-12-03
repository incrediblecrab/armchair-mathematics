{
  "action": "swarm",
  "reason": "It suffices to test maximal point stabilizers: if H ≤ M < G, every derangement on G/M is also a derangement on G/H. For nonabelian simple G both actions are faithful. This permits a broad search without a permutation-degree cutoff.",
  "hypothesis": {
    "idea": "Search maximal-subgroup coset actions in parallel: scan available character tables and class fusions, independently identify which action attains 89/325 and test its family, and examine small-field classical groups beyond the table range.",
    "why": "A high-degree action can be tested using conjugacy classes alone. The equality case provides a targeted lead: a neighboring family member need only move slightly below the bound.",
    "compute": "For each explicit pair (G,M), determine exactly which G-classes meet M using a verified class fusion or the coset permutation character. Sum the sizes of the missed classes to obtain D. Flag 325D < 89|G| and retain the class labels and sizes as a certificate; do not infer class incidence from element orders alone."
  }
}
