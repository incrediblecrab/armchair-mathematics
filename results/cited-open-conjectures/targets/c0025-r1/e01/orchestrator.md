{
  "action": "swarm",
  "reason": "It suffices to test maximal point stabilizers: enlarging a stabilizer can only decrease the derangement proportion. This makes an exact catalogue search and a targeted search near the proposed bound complementary.",
  "hypothesis": {
    "idea": "A maximal-subgroup coset action may fall below 89/325 in the same family as an equality case, or in a simple group missed by small-degree searches.",
    "why": "Equality requires 325 to divide the group order. That filter can locate tight examples without assuming it applies to counterexamples.",
    "compute": "In parallel, scan simple groups with tables of marks or known primitive permutation characters; identify equality cases and test neighboring family parameters; and examine classical groups over small fields in their point, subspace, and form actions. For each candidate G/H, sum the sizes of exactly those G-classes where the coset permutation character is zero. Report G, H, the class sum D, and the integer margin 325D−89|G|; a negative margin is decisive."
  }
}
