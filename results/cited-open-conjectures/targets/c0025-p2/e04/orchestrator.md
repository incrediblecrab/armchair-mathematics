{
  "action": "deepen",
  "reason": "A table of marks can certify every maximal-stabilizer action of a simple group in one exact calculation, without class fusions or permutation characters. This tests unexamined stabilizers rather than refining bounds for actions already excluded.",
  "hypothesis": {
    "idea": "Search every nonabelian simple group with a full table in GAP's TomLib for a maximal subgroup H with 325 times the derangement count below 89|G|.",
    "why": "Let M[H,K] be the number of cosets in G/H fixed by K, and let x[K] count elements g whose generated subgroup is conjugate to K. Burnside's lemma gives Mx = |G|·1 because every coset action is transitive. The table is triangular with nonzero diagonal, so this determines the counts exactly. An element counted by x[K] deranges G/H precisely when M[H,K] = 0.",
    "compute": "Solve once per table by exact triangular substitution. For each maximal H, sum x[K] over zero entries in row H to get D. Check the orientation against PSL_3(2) on seven points, where D = 48 of 168. For any strict hit, report G, H, the coset index, the nonzero omitted counts, and the positive integer 89|G| − 325D. If none hits, report the smallest D/|G| and the scope scanned."
  }
}
