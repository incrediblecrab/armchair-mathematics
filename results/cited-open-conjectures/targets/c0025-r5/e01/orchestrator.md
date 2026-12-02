{
  "action": "swarm",
  "reason": "It suffices to test maximal point stabilizers: if H ≤ M < G, every derangement on G/M is also one on G/H. This reduces the search to primitive actions without imposing a degree cutoff.",
  "hypothesis": {
    "idea": "Search known maximal-subgroup actions by character tables, in parallel with family calculations for classical groups over small fields.",
    "why": "PSL(3,2) on seven points gives 2/7, already close to 89/325. Small-field actions merit targeted checks, while character tables can detect exceptional cases even when the permutation degree is large.",
    "compute": "For each maximal subgroup M with verified class fusion or a known coset permutation character, sum the sizes D of G-classes that do not meet M; equivalently, sum where Ind_M^G(1) vanishes. Test 325D < 89|G| exactly. Record equality cases separately, and require an explicit (G,M) and class-size certificate for any strict hit."
  }
}
