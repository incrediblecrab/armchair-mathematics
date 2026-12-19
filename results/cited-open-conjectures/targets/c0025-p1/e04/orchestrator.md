{
  "action": "deepen",
  "reason": "The log contains exact results for individual actions but no coverage list for the proposed class-table census. Missing subgroup fusions need not block that search: the two character tables alone can often rule out a stabilizer.",
  "hypothesis": {
    "idea": "A tabled simple group may have a maximal coset action below 89/325 that was skipped because its class fusion was unavailable.",
    "why": "Each ambient class meeting the stabilizer H needs a distinct H-class as a witness. This limits the total weight of classes that can fix a point, even when their fusion is unknown.",
    "compute": "Scan tabled simple groups with listed maximal subgroups. For each stored fusion, sum 1/|C_G(x)| over ambient classes outside its image. Otherwise form a bipartite graph on H-classes and G-classes: allow an edge when element orders agree and |C_H(h)| divides |C_G(x)|. Give it weight 1/|C_G(x)|. If the maximum matching weight is W, then δ≥1−W. Discard pairs with 1−W≥89/325; for survivors obtain an actual fusion or coset permutation character and compute the exact missing-class sum. Report the smallest exact proportion and distinguish unresolved pairs from exclusions. A matching alone cannot certify a violation."
  }
}
