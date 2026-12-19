{
  "action": "deepen",
  "reason": "Seven-sets are the smallest unresolved patterns at n=35. The six-row seeds can be tested directly on each seven-set: rank six is enough, even if no single six-subset works on every translate.",
  "hypothesis": {
    "idea": "Every unresolved seven-set has a sharp certificate obtained by appending one or two period-five rows to a six-row seed.",
    "why": "On a rank-six translate, the seven columns have a unique nonzero dependency. An appended row breaks it exactly when its dot product with that dependency is 1. Shifting by five preserves the dependency up to translation, so a period-five row needs to satisfy only five equations.",
    "compute": "For each unresolved affine representative B, try the 46 seeds and units u. For t=0,...,4, require rank six on B+t and reduce its dependency to a five-bit vector p_t by taking parity in each residue class mod 5. Solve p_t·h=1 for all five t. On success, record the seed, u and h and verify 128 distinct subset XORs on all 35 translates. For survivors, try the 155 two-dimensional spaces of period-five rows. For each resulting rank-eight code, form D from all nonzero coefficient vectors whose word vanishes on some B+t. If no distinct x,y in D have x+y in D, each coset holds at most two family members, proving the sharp bound 2·2^27=2^28. Report failed searches as unresolved, not as counterexamples."
  }
}
