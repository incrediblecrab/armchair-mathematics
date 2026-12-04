{
  "action": "team",
  "reason": "Slacks 12 and 13 admit a shared pruning bound without transferring any conflict cover between them. Test that bound in parallel with two unrestricted witness searches: one at the smallest open case, one at the odd slack.",
  "hypothesis": {
    "idea": "Bound each fixed-(u,c) fibre by a smaller solved instance. Separately, search for a profitable exchange against an entire best product, allowing outsiders from every construction at once.",
    "why": "For two masks in the same fibre, |W∩V|≥D≥max(2u,2c+|W|+|V|−s). Thus the masks themselves form a (2u,2c)-family on [s]. For positive u,c its slack is at most 9; when one is zero, Katona suffices. For u+c≤5 the resulting fibre caps at s=13 are exactly twice those at s=12, as is the product benchmark. The root pruning decisions therefore coincide, even though the conflict graphs differ.",
    "compute": "1. For s=12 verify the symmetric fibre caps, listed by u and then c≥u with u+c≤5: (4096,1586,794,299,79,13); (484,185,56,11); (49,9). Sum cap(u,c)·binom(p,u)·binom(q,c) over all ordered fibres and retain only pairs exceeding M. 2. At (16,2,2), fix the 8649-set product Q. For selected outside types S, the exact gain is weight(S)−weight(N_Q(S)) if S is compatible. Maximize the relaxed gain by min-cut, with each outsider implying deletion of every conflicting Q-type. Prune at gain ≤0; if the selected outsiders conflict, branch on forbidding either endpoint. A compatible positive optimum gives the full witness S∪(Q minus N_Q(S)). 3. Independently run rank-gate search at (17,2,2), targeting 17299 sets. Recompute odd-slack conflicts directly and cap each residual fibre by the smaller of its surviving mask count and its proved cap. Retain explicit winning types or replayable bounds."
  }
}
