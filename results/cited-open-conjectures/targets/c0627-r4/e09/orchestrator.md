{
  "action": "deepen",
  "reason": "At W=14 all thirteen carriers have two reserves. This makes both signs of every ternary relation available: even if one reserve choice hits a token-sum hole, its negative may force a completion for every lift. The same test applies to the fully doubled reserve carriers at W=15.",
  "hypothesis": {
    "idea": "Every remaining thirteen-carrier profile admits a pair of opposite reserve choices whose token completions cover all possible lifted sums.",
    "why": "On carriers with two reserves, take a nonzero ternary relation b among the augmented residues (a_i,1). Represent b and its negative c by coefficients 0,1,2. Both choices have residue sum zero and lengths divisible by three. Their lifted sums divided by three, u_b and u_c, satisfy u_b+u_c=v, where v is the sum of a_i over the support of b: the two coefficients add to three at each used carrier. At W=14 the relation space has dimension at least eight.",
    "compute": "Set j=sum(b_i)/3 and F(j)=Σ_(12−j) ∪ Σ_(3−j), taking invalid token counts as empty. Test whether F(j) ∪ (−v−F(sum(c_i)/3)) equals F₃⁴. Equality certifies that b or c completes 36 or nine terms for every lift. Start on active carriers alone; extend only unresolved residue placements, allowing repeated residues and pruning as soon as a relation certifies coverage. Apply the same test to the unresolved W=15 profiles using only carriers with two reserves. Report surviving placements as misses of this test, not counterexamples."
  }
}
