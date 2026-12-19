{
  "action": "deepen",
  "reason": "The evidence favors positivity, but there is a specific cancellation worth testing: splitting a tip density at the second-largest part produces an individually negative contribution from a valid intermediate partition. The question is whether the other intermediate partitions must compensate for it.",
  "hypothesis": {
    "idea": "Search for a connected core of width at least 15 where compensation fails. Split by part size rather than by corner subsets, so a negative contribution can be tracked as the shape grows.",
    "why": "Let Z_m be containment on strict partitions of width at most m, and let D_m[a,b]=1 when b is a with its largest part deleted (empty maps to empty), zero otherwise. For outer shape (m+1,b) and inner shape a, the tip density is the entrywise transform T of G_m(u)=Z_m^u D_m Z_m^(−u), where T sends binom(u,j) to (x−1)^j. Put S_m(u)=sum_{v=0}^{u−1}G_m(v). Splitting indices by absence or presence of part m+1 gives G_{m+1}(u)=[[S_m(u+1),−S_m(u+1)S_m(u)],[I,−S_m(u)]]. Already for m=1, the intermediate partition (1) in the upper-right block for (3,2,1)/(1) contributes T[−binom(u+1,2)binom(u,2)]=3x(1−x)^2(1−2x), exactly −9/128 at x=3/4. This is a negative summand, not a counterexample.",
    "compute": "Starting with G_0=1, reproduce that summand and its compensating term. Then search irregular narrow bands beyond width 14, ranking mutations by the full density divided by the sum of absolute intermediate contributions at x=3/4, 7/8 and their reflections. Recompute any negative full density by the independent corner recurrence. For a surviving candidate, choose finite ribbon lengths and report explicit strict partitions and an exact negative slope from strict-chain counts."
  }
}
